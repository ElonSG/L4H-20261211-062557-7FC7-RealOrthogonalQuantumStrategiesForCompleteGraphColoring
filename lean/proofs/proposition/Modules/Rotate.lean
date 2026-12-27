import SplitGap

noncomputable section
namespace LW
open Matrix DisproofGap
variable {a b n : ℕ}

lemma translated_norm (M : Mat a a) (C : Mat a b) (x : Fin a → ℝ)
    (he : C*Cᴴ = diag x) :
    q (M*C) = ∑ j, x j * ∑ i, Complex.normSq (M i j) := by
  have w : q (M*C) = (Mᴴ*M*(C*Cᴴ)).trace.re := by
    rw [q,ip,conjTranspose_mul,Matrix.mul_assoc,trace_mul_comm Cᴴ,Matrix.mul_assoc,
      Matrix.mul_assoc,Matrix.mul_assoc]
  rw [w,he,LW.diag,trace,Complex.re_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Matrix.diag_apply,Matrix.mul_diagonal,Matrix.mul_apply,Finset.sum_mul,
    Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp [Complex.normSq_apply]
  ring

lemma reweighted {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : (α ⊕ β) ≃ Fin a) (M : Mat a a) (x : Fin a → ℝ) :
    weightedSq (M.submatrix e e) (x ∘ e) =
      ∑ j, x j * ∑ i, Complex.normSq (M i j) := by
  unfold weightedSq
  apply Fintype.sum_equiv e
  intro j
  dsimp only [Function.comp_apply,submatrix_apply]
  rw [Equiv.sum_comp e (fun i => Complex.normSq (M i (e j)))]

lemma refrob {α : Type} [Fintype α] (e : α ≃ Fin a) (M : Mat a a) :
    frobSq (M.submatrix e e) = q M := by
  rw [formula]
  apply Fintype.sum_equiv e; intro i
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

lemma transfer_sq (C : Mat a b) (U X : Mat a a) (x : Fin a → ℝ) (r : ℝ)
    (hu : Uni U) (he : Uᴴ*(C*Cᴴ)*U = diag x) :
    (∑ j, x j * ∑ i, Complex.normSq ((Uᴴ*X*U-(r:ℂ)•(1:Mat a a)) i j)) =
      q (X*C-r•C) := by
  have w : (Uᴴ*C)*(Uᴴ*C)ᴴ = diag x := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc Uᴴ C,he]
  rw [← translated_norm _ _ _ w,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ U,hu.2,Matrix.mul_one,Matrix.mul_assoc]
  have v : (r:ℂ)•(Uᴴ*C) = r•(Uᴴ*C) := by ext; simp [Complex.real_smul]
  rw [v,← Matrix.mul_smul,← Matrix.mul_sub]
  exact preserveL (adjUni hu) _ _

lemma transfer_comm (C : Mat a b) (U P : Mat a a) (x : Fin a → ℝ)
    (hu : Uni U) (he : Uᴴ*(C*Cᴴ)*U = diag x) :
    q ((Uᴴ*P*U)*diag x-diag x*(Uᴴ*P*U)) =
    q (P*(C*Cᴴ)-(C*Cᴴ)*P) := by
  rw [← he,← conj_mul hu,← conj_mul hu,← Matrix.sub_mul,← Matrix.mul_sub,preserveQ hu hu]
end LW
