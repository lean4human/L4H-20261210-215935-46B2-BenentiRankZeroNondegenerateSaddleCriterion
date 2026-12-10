import Mathlib

def wishpool_target_prop : Prop :=
  ∀ k : ℕ,
    let coefficientPolynomial (w : Fin (k + 1) → ℝ) : Polynomial ℝ :=
      Finset.univ.sum fun i : Fin (k + 1) => Polynomial.C (w i) * Polynomial.X ^ (k - i.val)

    let spectralPolynomial (w : Fin (k + 1) → ℝ) : Polynomial ℝ :=
      Polynomial.X ^ (k + 1) + coefficientPolynomial w

    let companion (w : Fin (k + 1) → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j =>
        if j.val = 0 then -w i else if j.val = i.val + 1 then 1 else 0

    let cometric (w : Fin (k + 1) → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun i j =>
        if i.val + j.val < k then 0
        else if i.val + j.val = k then 1
        else w ⟨i.val + j.val - k - 1, by
          have hi := i.isLt
          have hj := j.isLt
          omega⟩

    let evaluateMatrix (a : Polynomial ℝ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      (Finset.range (a.natDegree + 1)).sum fun j => a.coeff j • M ^ j

    let potentialDomain (b : Polynomial ℝ) (w : Fin (k + 1) → ℝ) : Prop :=
      (evaluateMatrix b (companion w)).det ≠ 0

    let potentialCoefficients (a b : Polynomial ℝ) (w : Fin (k + 1) → ℝ) :
        Fin (k + 1) → ℝ :=
      let M := companion w
      let symmetry := evaluateMatrix a M * (evaluateMatrix b M)⁻¹
      fun i => symmetry i (Fin.last k)

    let cofactorCoefficient (w : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
        Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      (companion w) ^ i.val +
        Finset.univ.sum fun j : Fin i.val =>
          w ⟨j.val, by
            have hi := i.isLt
            have hj := j.isLt
            omega⟩ • (companion w) ^ (i.val - 1 - j.val)

    let configuration (z : Fin 2 × Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
      fun i => z (0, i)

    let momentum (z : Fin 2 × Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
      fun i => z (1, i)

    let firstIntegral (a b : Polynomial ℝ) (i : Fin (k + 1))
        (z : Fin 2 × Fin (k + 1) → ℝ) : ℝ :=
      let w := configuration z
      let p := momentum z
      let kinetic := cofactorCoefficient w i * cometric w
      (Finset.univ.sum fun u : Fin (k + 1) =>
        Finset.univ.sum fun v : Fin (k + 1) => p u * kinetic u v * p v) / 2 +
        potentialCoefficients a b w i

    let basisVector (i : Fin 2 × Fin (k + 1)) : Fin 2 × Fin (k + 1) → ℝ :=
      fun j => if j = i then 1 else 0

    let hessian (H : (Fin 2 × Fin (k + 1) → ℝ) → ℝ)
        (z u v : Fin 2 × Fin (k + 1) → ℝ) : ℝ :=
      fderiv ℝ (fun y => fderiv ℝ H y v) z u

    let linearizedFlow (H : (Fin 2 × Fin (k + 1) → ℝ) → ℝ)
        (z : Fin 2 × Fin (k + 1) → ℝ) :
        Matrix (Fin 2 × Fin (k + 1)) (Fin 2 × Fin (k + 1)) ℝ :=
      Matrix.of fun i j =>
        if i.1 = 0 then hessian H z (basisVector j) (basisVector (1, i.2))
        else -hessian H z (basisVector j) (basisVector (0, i.2))

    let splitWithDistinctRoots {ι : Type} [Fintype ι]
        (a : Polynomial ℝ) (r : ι → ℝ) : Prop :=
      Function.Injective r ∧ a = Finset.univ.prod (fun i => Polynomial.X - Polynomial.C (r i))

    let isNondegenerateRankZeroSaddle (a b : Polynomial ℝ)
        (z : Fin 2 × Fin (k + 1) → ℝ) : Prop :=
      (∀ i : Fin (k + 1), fderiv ℝ (firstIntegral a b i) z = 0) ∧
      ∃ (weights : Fin (k + 1) → ℝ) (r : Fin 2 × Fin (k + 1) → ℝ),
        let H : (Fin 2 × Fin (k + 1) → ℝ) → ℝ := fun y =>
          Finset.univ.sum fun i : Fin (k + 1) => weights i * firstIntegral a b i y
        (∀ i, r i ≠ 0) ∧ splitWithDistinctRoots (linearizedFlow H z).charpoly r

    let saddleCriterion (a b : Polynomial ℝ) (z : Fin 2 × Fin (k + 1) → ℝ) : Prop :=
      let w := configuration z
      let chi := spectralPolynomial w
      let P := a - b * coefficientPolynomial (potentialCoefficients a b w)
      momentum z = 0 ∧ chi ^ 2 ∣ P ∧
        ∃ q : Fin (k + 1) → ℝ, splitWithDistinctRoots chi q ∧
          ∀ i, P.derivative.derivative.eval (q i) / b.eval (q i) < 0

    let bkmParameters (n : ℕ) (c m : Polynomial ℝ) : Prop :=
      1 < n ∧ c.Monic ∧ c.natDegree = 2 * (k + 1) + n ∧
        c.coeff (2 * (k + 1) + n - 1) = 0 ∧
        m ≠ 0 ∧ m.natDegree ≤ n ∧ ¬ m ∣ c

    ∀ (n : ℕ) (c m a b : Polynomial ℝ),
      bkmParameters n c m → b ≠ 0 → c * b = m * a →
      ((a = c ∧ b = m) ∨ IsCoprime a b) →
      ∀ z : Fin 2 × Fin (k + 1) → ℝ, potentialDomain b (configuration z) →
        (isNondegenerateRankZeroSaddle a b z ↔ saddleCriterion a b z)
