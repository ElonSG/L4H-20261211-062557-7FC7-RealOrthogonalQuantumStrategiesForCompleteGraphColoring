import Aggregate

noncomputable section
open Matrix
namespace LW

abbrev CMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def OrthonormalColumns {d : ℕ} (M : CMat d) : Prop :=
  ∀ j k : Fin d,
    ∑ i : Fin d, star (M i j) * M i k = if j = k then 1 else 0

lemma orthonormalColumns_gram {d : ℕ} {M : CMat d}
    (hM : OrthonormalColumns M) : Mᴴ * M = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, one_apply]
  exact hM j k

lemma unitary_of_columns {d : ℕ} {M : CMat d} (hM : OrthonormalColumns M) : Uni M :=
  ⟨orthonormalColumns_gram hM, mul_eq_one_comm.mp (orthonormalColumns_gram hM)⟩

lemma transpose_unitary {d : ℕ} {M : CMat d} (hM : Uni M) : Uni Mᵀ := by
  constructor
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hM.2, transpose_one]
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hM.1, transpose_one]

def colorDiagonal {d m : ℕ} (color : Fin d → Fin m) (a : Fin m) : CMat d :=
  diagonal (fun i => if color i = a then 1 else 0)

def colorProjector {d m : ℕ} (M : CMat d) (color : Fin d → Fin m) (a : Fin m) : CMat d :=
  Mᴴ * colorDiagonal color a * M

lemma colorDiagonal_self {d m : ℕ} (color : Fin d → Fin m) (a : Fin m) :
    (colorDiagonal color a)ᴴ = colorDiagonal color a := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : color i = a <;> simp [colorDiagonal, hi]
  · simp [colorDiagonal, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

lemma colorDiagonal_idem {d m : ℕ} (color : Fin d → Fin m) (a : Fin m) :
    colorDiagonal color a * colorDiagonal color a = colorDiagonal color a := by
  unfold colorDiagonal
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : color i = a <;> simp [h]

lemma colorDiagonal_orthogonal {d m : ℕ} (color : Fin d → Fin m)
    {a b : Fin m} (hab : a ≠ b) :
    colorDiagonal color a * colorDiagonal color b = 0 := by
  unfold colorDiagonal
  rw [diagonal_mul_diagonal, ← diagonal_zero]
  congr 1
  funext i
  by_cases h : color i = a
  · simp [h, hab]
  · simp [h]

lemma colorDiagonal_complete {d m : ℕ} (color : Fin d → Fin m) :
    ∑ a : Fin m, colorDiagonal color a = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [colorDiagonal, Matrix.sum_apply, eq_comm]
  · simp [colorDiagonal, Matrix.sum_apply, h]

lemma colorProjector_pr {d m : ℕ} {M : CMat d}
    (hM : OrthonormalColumns M) (color : Fin d → Fin m) (a : Fin m) :
    Pr (colorProjector M color a) :=
  conj_pr (unitary_of_columns hM) ⟨colorDiagonal_self color a, colorDiagonal_idem color a⟩

lemma colorProjector_orthogonal {d m : ℕ} {M : CMat d}
    (hM : OrthonormalColumns M) (color : Fin d → Fin m)
    {a b : Fin m} (hab : a ≠ b) :
    colorProjector M color a * colorProjector M color b = 0 := by
  unfold colorProjector
  rw [← conj_mul (unitary_of_columns hM), colorDiagonal_orthogonal color hab,
    Matrix.mul_zero, Matrix.zero_mul]

lemma colorProjector_complete {d m : ℕ} {M : CMat d}
    (hM : OrthonormalColumns M) (color : Fin d → Fin m) :
    ∑ a : Fin m, colorProjector M color a = 1 := by
  unfold colorProjector
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, colorDiagonal_complete, Matrix.mul_one,
    orthonormalColumns_gram hM]

lemma pr_transpose {d : ℕ} {M : CMat d} (h : Pr M) : Pr Mᵀ := by
  constructor
  · rw [conjTranspose_transpose_eq_transpose_conjTranspose, h.1]
  · rw [← transpose_mul, h.2]

lemma colorProjector_complete_family {d n : ℕ} {M : Fin n → CMat d}
    (hM : ∀ x, OrthonormalColumns (M x)) (colors : Fin n → Fin d → Fin 3) :
    Complete (fun k x => colorProjector (M x) (colors x) k) :=
  ⟨fun k x => colorProjector_pr (hM x) (colors x) k,
    fun x => colorProjector_complete (hM x) (colors x)⟩

lemma colorProjector_complete_transpose {d n : ℕ} {M : Fin n → CMat d}
    (hM : ∀ x, OrthonormalColumns (M x)) (colors : Fin n → Fin d → Fin 3) :
    Complete (fun k x => (colorProjector (M x) (colors x) k)ᵀ) := by
  refine ⟨fun k x => pr_transpose (colorProjector_pr (hM x) (colors x) k), fun x => ?_⟩
  ext i j
  have h := congrFun (congrFun (colorProjector_complete (hM x) (colors x)) j) i
  simpa [Matrix.sum_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm] using h

def frozenAmplitude {d e : ℕ} (S : Mat d e) (A : CMat d) (B : CMat e)
    (i : Fin d) (j : Fin e) : ℂ :=
  ∑ u : Fin d, ∑ v : Fin e, A i u * B j v * S u v

lemma frozenAmplitude_eq {d e : ℕ} (S : Mat d e) (A : CMat d) (B : CMat e)
    (i : Fin d) (j : Fin e) :
    frozenAmplitude S A B i j = (A * S * Bᵀ) i j := by
  unfold frozenAmplitude
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma amplitude_norm {d e : ℕ} (S : Mat d e) {A : CMat d} {B : CMat e}
    (hA : OrthonormalColumns A) (hB : OrthonormalColumns B) :
    (∑ i, ∑ j, Complex.normSq (frozenAmplitude S A B i j)) = q S := by
  simp only [frozenAmplitude_eq, ← formula]
  exact (preserveR (transpose_unitary (unitary_of_columns hB)) (A*S) (A*S)).trans
    (preserveL (unitary_of_columns hA) S S)

lemma colorProjector_amplitude {d e m : ℕ} (S : Mat d e) {A : CMat d} {B : CMat e}
    (hA : OrthonormalColumns A) (hB : OrthonormalColumns B)
    (colorA : Fin d → Fin m) (colorB : Fin e → Fin m) (k : Fin m) :
    q (colorProjector A colorA k * S * (colorProjector B colorB k)ᵀ) =
      ∑ i, ∑ j, if colorA i = k ∧ colorB j = k then
        Complex.normSq (frozenAmplitude S A B i j) else 0 := by
  have hB' : Uni Bᵀ := transpose_unitary (unitary_of_columns hB)
  have factor :
      colorProjector A colorA k * S * (colorProjector B colorB k)ᵀ =
        Aᴴ * (colorDiagonal colorA k * (A * S * Bᵀ) * colorDiagonal colorB k) *
          (Bᵀ)ᴴ := by
    simp only [colorProjector,colorDiagonal, transpose_mul, diagonal_transpose,
      conjTranspose_transpose_eq_transpose_conjTranspose, Matrix.mul_assoc]
  rw [factor, preserveQ (unitary_of_columns hA) (adjUni hB'), formula]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [colorDiagonal, mul_diagonal, diagonal_mul, frozenAmplitude_eq]
  by_cases hi : colorA i = k <;> by_cases hj : colorB j = k <;> simp [hi, hj]

lemma frozenAgreement {d e m : ℕ} (S : Mat d e) {A : CMat d} {B : CMat e}
    (hA : OrthonormalColumns A) (hB : OrthonormalColumns B)
    (colorA : Fin d → Fin m) (colorB : Fin e → Fin m) :
    (∑ i, ∑ j, if colorA i = colorB j then
      Complex.normSq (frozenAmplitude S A B i j) else 0) =
        ∑ k, q (colorProjector A colorA k * S * (colorProjector B colorB k)ᵀ) := by
  simp only [colorProjector_amplitude S hA hB]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : colorA i = colorB j
  · simp [h, eq_comm]
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (fun h' => h (h'.1.trans h'.2.symm))

end LW


