import Obstruction

noncomputable section
open Matrix
namespace LW
variable {a b n : ℕ}

lemma three (A : Fin 3 → Mat a b) : q (∑ i, A i) ≤ 3 * ∑ i, q (A i) := by
  simpa only [Fin.sum_univ_three] using qtriple (A 0) (A 1) (A 2)

lemma stable (A B : Mat a b) : 4*q B ≤ 5*q A + 20*q (A-B) := by
  have h := nn (A+(4:ℝ)•(A-B))
  rw [qadd,qscale,sc,minus] at h
  change 0 ≤ q A + 4^2*q (A-B) + 2*(4*(q A-ip A B)) at h
  rw [qsub] at h ⊢
  linarith

lemma choose_heavy (V : Mat 1 a) (S : Mat a b) (C : Fin 3 → Mat a b)
    (hv : q V = 1) (hbig : 1/3 ≤ q (V*S))
    (hclose : q ((∑ k, C k)-S) ≤ 1152/10^18) :
    ∃ k, 1/36 ≤ q (V*C k) := by
  by_contra! h
  have d := submult V ((∑ k, C k)-S)
  rw [hv,one_mul,Matrix.mul_sub,Matrix.mul_sum] at d
  have b := three (fun k => V*C k)
  have w := stable (∑ k, V*C k) (V*S)
  rw [Fin.sum_univ_three (fun i => q (V*C i))] at b
  linarith only [hbig,hclose,d,b,w,h 0,h 1,h 2]

theorem obstruction_of_score (P : Fam n a) (R : Fam n b) (S : Mat a b)
    (hp : Complete P) (hr : Complete R) (hn : (10:ℝ)^18 ≤ n)
    (hs : q S = 1) (V : Mat 1 a) (hv : q V = 1) (hbig : 1/3 ≤ q (V*S)) :
    score P R S ratio < ratio^2 := by
  by_contra! hscr
  have hn' : (0:ℝ) < n := by linarith
  have rl : 1 ≤ ratio := by norm_num [ratio]
  have ru : ratio ≤ 2 := by norm_num [ratio]
  have t := error_total P R S ratio hp hr hn' hs hscr ru rl
  have totalBound := t.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn)
  choose C hC using fun k => approximate (P k) (R k) (hp.1 k) (hr.1 k) S ratio rl ru (by linarith)
  let O (k : Fin 3) := overlap (∑ i,P k i) (∑ i,R k i) S n
  have close (k : Fin 3) : q (C k-O k) ≤ err (P k) (R k) S ratio := (hC k).close
  have H := three (fun k => C k-O k)
  rw [Finset.sum_sub_distrib,show ∑ k, O k = S from aggregate P R S hp hr hn'] at H
  have D := Finset.sum_le_sum (s:=Finset.univ) fun k _ => close k
  obtain ⟨k,hk⟩ := choose_heavy V S C hv hbig (by linarith only [H,D,totalBound])
  have errBound : err (P k) (R k) S ratio ≤ 384/10^18 :=
    le_trans (Finset.single_le_sum (f:=fun i => err (P i) (R i) S ratio)
      (fun i _ => (nn _).trans (close i)) (Finset.mem_univ k)) totalBound
  have hc : q (C k) ≤ 1 := (hC k).contract.trans hs.le
  refine obstruct (P k) (hp.1 k) V (C k) hv hc hk ?_ ?_
  · linarith only [(hC k).eigen,errBound]
  have c := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    comm_bound (P k i) (R k i) (C k) (hr.1 k i).1 (hp.1 k i).1 hc
  rw [← Finset.mul_sum] at c
  linarith only [(hC k).intertwine,errBound,c]
end LW
