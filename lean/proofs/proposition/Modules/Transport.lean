import Truncate
open Matrix LowWeight
noncomputable section
namespace LW
variable {a b n : ℕ}

structure Estimate (X : Mat a a) (Y : Mat b b) (S U V C : Mat a b) (r N : ℝ) : Prop where
  split : U+V=S
  contract : q C ≤ q S
  close : q (C - overlap X Y S N) ≤ limitCost X Y S r N - 2*r*mass X Y U V
  cost : q (X*C-r•C) + (ip (C-(2:ℝ)•U) (X*(C-(2:ℝ)•U)) +
        ip (C-(2:ℝ)•V) ((C-(2:ℝ)•V)*Y)) ≤
        4096*(limitCost X Y S r N - 2*r*mass X Y U V)

lemma diag_est (S : Mat a b) (x : Fin a → ℝ) (y : Fin b → ℝ) (r N : ℝ)
    (hr : 1 ≤ r) (hr' : r ≤ 2) (hn : 32 ≤ N)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) N) (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) N) :
    ∃ U V C, Estimate (diag x) (diag y) S U V C r N := by
  choose u v hs hu hv using fun i j => LowWeight.split (x i) (y j) (hx i).1 (hy j).1
  let c : Mask a b := fun i j => cut (x i) (y j)
  refine ⟨mask S u,mask S v,mask S c,?_,?_,?_,?_⟩
  · ext i j
    simp only [Matrix.add_apply,mask,← add_mul,← Complex.ofReal_add,hs,Complex.ofReal_one,one_mul]
  · rw [mask_q,formula]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    dsimp only [c,cut]
    split <;> simp [Complex.normSq_nonneg]
  · rw [budget_d S x y r N u v hu,overlap_d,show mask S c - mask S (fun i j => 1-(x i+y j)/N) =
        mask S (fun i j => c i j-(1-(x i+y j)/N)) by
          simpa only [one_smul,one_mul] using mask_diff S c (fun i j => 1-(x i+y j)/N) 1,mask_q]
    exact avg_le S _ _ fun i j =>
      (balance r N (x i) (y j) hr hr' hn (hx i).1 (hy j).1 (hx i).2 (hy j).2).2.1
  rw [budget_d S x y r N u v hu]
  exact mask_estimate S x y r N c u v (fun _ _ => rfl) hv hr hr' hn hx hy

lemma transfer {X : Mat a a} {Y : Mat b b} {S U V C : Mat a b} {r N : ℝ}
    {L : Mat a a} {R : Mat b b} (hl : Uni L) (hr : Uni R)
    (e : Estimate (Lᴴ*X*L) (Rᴴ*Y*R) (Lᴴ*S*R) (Lᴴ*U*R) (Lᴴ*V*R) (Lᴴ*C*R) r N) :
    Estimate X Y S U V C r N := by
  have hs := e.split
  rw [← Matrix.add_mul,← Matrix.mul_add] at hs
  have w := congrArg (fun A : Mat a b => L*A*Rᴴ) hs
  simp only [← Matrix.mul_assoc,hl.2,Matrix.one_mul] at w
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hr.2,Matrix.mul_one,Matrix.mul_one] at w
  have h := e.close
  have k := e.cost
  have t := e.contract
  have ov : overlap (Lᴴ*X*L) (Rᴴ*Y*R) (Lᴴ*S*R) N = Lᴴ*(overlap X Y S N)*R := by
    simp only [overlap,← conj_mul hl,← conj_mul hr,Matrix.mul_sub,Matrix.mul_add,
      Matrix.mul_smul,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul]
  have d : ∀ (A B : Mat a b) (t : ℝ), Lᴴ*A*R-t•(Lᴴ*B*R)=Lᴴ*(A-t•B)*R := by
    intros; rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul]
  have m : mass (Lᴴ*X*L) (Rᴴ*Y*R) (Lᴴ*U*R) (Lᴴ*V*R) = mass X Y U V := by
    rw [mass, ← conj_mul hl, ← conj_mul hr,preserve hl hr,preserve hl hr]; rfl
  have l : limitCost (Lᴴ*X*L) (Rᴴ*Y*R) (Lᴴ*S*R) r N = limitCost X Y S r N := by
    rw [limitCost,ov,← conj_mul hl,← conj_mul hr,preserve hl hr,preserveQ hl hr,preserve hl hr]; rfl
  rw [l,m,ov,← Matrix.sub_mul,← Matrix.mul_sub,preserveQ hl hr] at h
  rw [preserveQ hl hr,preserveQ hl hr] at t
  simp only [l,m,d,← conj_mul hl,← conj_mul hr,preserveQ hl hr,preserve hl hr] at k
  exact ⟨w,t,h,k⟩

lemma estimates (P : Fin n → Mat a a) (R : Fin n → Mat b b)
    (hp : ∀ i, Pr (P i)) (hq : ∀ i, Pr (R i)) (S : Mat a b) (r : ℝ)
    (hr : 1 ≤ r) (hr' : r ≤ 2) (hn : 32 ≤ (n:ℝ)) :
    ∃ U V C, Estimate (∑ i, P i) (∑ i, R i) S U V C r n := by
  obtain ⟨L,x,hl,ex,hx⟩ := proj_basis P hp
  obtain ⟨W,y,hw,ey,hy⟩ := proj_basis R hq
  obtain ⟨U,V,C,h⟩ := diag_est (Lᴴ*S*W) x y r n hr hr' hn hx hy
  have inv (A : Mat a b) : Lᴴ*(L*A*Wᴴ)*W=A := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl.1,Matrix.one_mul,Matrix.mul_assoc,
      hw.1,Matrix.mul_one]
  refine ⟨L*U*Wᴴ,L*V*Wᴴ,L*C*Wᴴ,transfer hl hw ?_⟩
  rw [ex,ey,inv,inv,inv]
  exact h

end LW
