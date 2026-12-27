import Simplex
import MeasurementBridge

noncomputable section
open Matrix
namespace LW
variable {a n : ℕ}

lemma columns_of_uni (M : Mat a a) (hm : Uni M) : OrthonormalColumns M := by
  intro j k
  have h := congrArg (fun X : Mat a a => X j k) hm.1
  simpa only [Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply] using h

lemma realize (P : Mat a a) (hp : Pr P) (b c : Fin 3)
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b ≠ c) :
    ∃ (U : Mat a a) (f : Fin a → Fin 3), OrthonormalColumns U ∧
        colorProjector U f 0 = P ∧ colorProjector U f c = 0 := by
  obtain ⟨V,x,hv,he⟩ := spectral P hp.1
  have hx : Pr (diag x) := he ▸ conj_pr hv hp
  have hbit (i : Fin a) : (x i:ℂ)=0 ∨ (x i:ℂ)=1 := by
    have eq := congrArg (fun A : Mat a a => A i i) hx.2
    simp only [diag,diagonal_mul_diagonal,diagonal_apply_eq] at eq
    have d : (x i:ℂ)*((x i:ℂ)-1) = 0 := by rw [mul_sub,eq,mul_one,sub_self]
    exact (mul_eq_zero.mp d).imp_right sub_eq_zero.mp
  let f (i : Fin a) := if (x i:ℂ)=0 then b else 0
  have e0 : colorDiagonal f 0 = diag x := by
    unfold colorDiagonal diag
    congr 1
    funext i
    rcases hbit i with h|h
    · have hv0 : x i = 0 := by exact_mod_cast h
      simp [f,hv0,hb]
    · have hv1 : x i = 1 := by exact_mod_cast h
      simp [f,hv1]
  have ec : colorDiagonal f c = 0 := by
    rw [colorDiagonal,← diagonal_zero]
    congr 1
    funext i
    unfold f
    by_cases h : (x i:ℂ)=0
    · rw [ite_eq_left h,ite_eq_right hbc]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm hc)]
  refine ⟨Vᴴ,f,columns_of_uni _ (adjUni hv),?_,?_⟩
  · rw [colorProjector,e0,← he,conjTranspose_conjTranspose,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,hv.2,Matrix.one_mul,Matrix.mul_assoc,hv.2,Matrix.mul_one]
  rw [colorProjector,ec,Matrix.mul_zero,Matrix.zero_mul]

def projected (A : Fin n → CMat a) (c : Fin n → Fin a → Fin 3) : Fam n a :=
  fun k i => colorProjector (A i) (c i) k

def projectedT (A : Fin n → CMat a) (c : Fin n → Fin a → Fin 3) : Fam n a :=
  fun k i => (colorProjector (A i) (c i) k)ᵀ

lemma score_one (F G : Fam n 65) (hn : 65 ≤ n)
    (hF : F 0 = Simplex.P) (hG : G 0 = Simplex.P)
    (hf : F 2 = 0) (hg : G 1 = 0) : score F G Simplex.S ratio = ratio^2 := by
  rw [score,Fin.sum_univ_three,hF,hG,hf,hg,Simplex.diagonal hn,Simplex.all_pairs hn]
  have eq0 : q (0 : Mat 65 65) = 0 := by simp [q,ip]
  simp only [same,total,Pi.zero_apply,Matrix.zero_mul,Matrix.mul_zero,eq0,Finset.sum_const_zero]
  ring

theorem witness (hn : 65 ≤ n) :
    ∃ (A B : Fin n → CMat 65) (c d : Fin n → Fin 65 → Fin 3),
      (∀ i, OrthonormalColumns (A i)) ∧ (∀ i, OrthonormalColumns (B i)) ∧
      score (projected A c) (projectedT B d) Simplex.S ratio = ratio^2 := by
  choose A c ha hf hu using fun i : Fin n =>
    realize (Simplex.P i) (Simplex.prP i) 1 2 (by decide) (by decide) (by decide)
  choose B d hb hg hv using fun i : Fin n =>
    realize (Simplex.P i)ᵀ (pr_transpose (Simplex.prP i)) 2 1 (by decide) (by decide) (by decide)
  refine ⟨A,B,c,d,ha,hb,score_one _ _ hn (funext hf) ?_ (funext hu) ?_⟩
  · funext i
    rw [projectedT,hg,transpose_transpose]
  · funext i
    rw [projectedT,hv,transpose_zero]; rfl
end LW
