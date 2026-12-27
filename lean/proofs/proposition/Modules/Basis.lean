import HS
open Matrix
open scoped ComplexOrder
noncomputable section
namespace LW
variable {a b c n : ℕ}
def Uni (U : Mat a a) := Uᴴ * U = 1 ∧ U * Uᴴ = 1

def diag (x : Fin a → ℝ) : Mat a a := diagonal fun i => (x i : ℂ)

lemma diagAt (x : Fin a → ℝ) (i : Fin a) : diag x i i = (x i : ℂ) :=
  diagonal_apply_eq _ _

lemma spectral (X : Mat a a) (hx : Xᴴ = X) :
    ∃ (U : Mat a a) (x : Fin a → ℝ), Uni U ∧ Uᴴ * X * U = diag x := by
  have h : X.IsHermitian := hx
  let U : Mat a a := h.eigenvectorUnitary
  have hu : Uni U := h.eigenvectorUnitary.property
  have eq : X = U * diag h.eigenvalues * Uᴴ := h.spectral_theorem
  refine ⟨U,h.eigenvalues,hu,?_⟩
  calc
    _ = Uᴴ * (U * diag h.eigenvalues * Uᴴ) * U :=
      congrArg (fun W => Uᴴ * W * U) eq
    _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu.1,one_mul,
      Matrix.mul_assoc,hu.1,mul_one]

lemma adjUni {U : Mat a a} (h : Uni U) : Uni Uᴴ := by
  unfold Uni; rw [conjTranspose_conjTranspose]; exact ⟨h.2,h.1⟩

lemma preserveL {U : Mat a a} (h : Uni U) (X Y : Mat a b) :
    ip (U*X) (U*Y) = ip X Y := by
  unfold ip
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,h.1,Matrix.one_mul]
lemma preserveR {V : Mat b b} (h : Uni V) (X Y : Mat a b) :
    ip (X*V) (Y*V) = ip X Y := by
  unfold ip
  rw [conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm Vᴴ,Matrix.mul_assoc,
    Matrix.mul_assoc Y,h.2,Matrix.mul_one]

lemma preserve {U : Mat a a} {V : Mat b b} (h : Uni U) (j : Uni V)
    (X Y : Mat a b) : ip (Uᴴ*X*V) (Uᴴ*Y*V) = ip X Y := by
  rw [preserveR j,preserveL (adjUni h)]

lemma preserveQ {U : Mat a a} {V : Mat b b} (h : Uni U) (j : Uni V)
    (X : Mat a b) : q (Uᴴ*X*V) = q X := preserve h j X X

lemma conj_mul {U : Mat a a} {V : Mat b b} {W : Mat c c} (h : Uni V)
    (X : Mat a b) (Y : Mat b c) :
    Uᴴ*(X*Y)*W = (Uᴴ*X*V)*(Vᴴ*Y*W) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V,h.2,Matrix.one_mul]

lemma conj_pr {U A : Mat a a} (h : Uni U) (ha : Pr A) : Pr (Uᴴ*A*U) := by
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha.1,mul_assoc]
  rw [← conj_mul h,ha.2]

lemma pr_diag {A : Mat a a} (ha : Pr A) (i : Fin a) :
    0 ≤ (A i i).re ∧ (A i i).re ≤ 1 := by
  have pos (B : Mat a a) (hb : Pr B) : 0 ≤ (B i i).re := by
    have p := Matrix.posSemidef_conjTranspose_mul_self B
    rw [hb.1,hb.2] at p
    exact (Complex.nonneg_iff.mp (p.diag_nonneg (i:=i))).1
  refine ⟨pos A ha,?_⟩
  have h := pos (1-A) ⟨by simp [ha.1],by simp [sub_mul,mul_sub,ha.2]⟩
  simpa [sub_nonneg] using h

lemma proj_basis (P : Fin n → Mat a a) (hp : ∀ i, Pr (P i)) :
    ∃ (U : Mat a a) (x : Fin a → ℝ), Uni U ∧ Uᴴ * (∑ i, P i) * U = diag x ∧
      ∀ j, x j ∈ Set.Icc (0:ℝ) (n:ℝ) := by
  obtain ⟨U,x,h,e⟩ := spectral (∑ i, P i) (by
    rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ => (hp i).1)
  refine ⟨U,x,h,e,?_⟩
  intro j
  have v := congrArg (fun X : Mat a a => (X j j).re) e
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Complex.re_sum,
    diagAt,Complex.ofReal_re] at v
  rw [← v]
  refine ⟨Finset.sum_nonneg (fun i _ => (pr_diag (conj_pr h (hp i)) j).1),?_⟩
  have le := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (pr_diag (conj_pr h (hp i)) j).2
  simpa using le
end LW
