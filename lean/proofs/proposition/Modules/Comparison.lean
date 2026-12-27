import ScoreBridge
import Realization
import Entropy

noncomputable section
namespace LW
open Matrix
variable {a b n : ℕ}

def bias (n : ℕ) : ℝ := 33/(32*(n:ℝ)+1)

lemma bias_ok (hn : 2 ≤ n) : 0 < bias n ∧ bias n < 1 ∧
    bias n/(n:ℝ)+(1-bias n)/((n:ℝ)*(n-1:ℝ)) =
      (1-bias n)/((n:ℝ)*(n-1:ℝ))*(2*ratio) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have h1 : (0:ℝ) < (n:ℝ)-1 := by linarith
  have h2 : (0:ℝ) < 32*(n:ℝ)+1 := by positivity
  unfold bias ratio
  refine ⟨by positivity,(div_lt_iff₀ h2).mpr (by linarith),?_⟩
  field_simp
  ring

theorem beats (hn : 10^18 ≤ n) (S : Mat a b) (A : Fin n → CMat a) (B : Fin n → CMat b)
    (c : Fin n → Fin a → Fin 3) (d : Fin n → Fin b → Fin 3)
    (hs : q S = 1) (ha : ∀ i, OrthonormalColumns (A i))
    (hb : ∀ i, OrthonormalColumns (B i)) (V : Mat 1 a) (hv : q V = 1)
    (hvs : 1/3 ≤ q (V*S)) :
    ∃ (F G : Fin n → CMat 65) (f g : Fin n → Fin 65 → Fin 3),
      (∀ i, OrthonormalColumns (F i)) ∧ (∀ i, OrthonormalColumns (G i)) ∧
      frozenWin S A B c d (bias n) < frozenWin Simplex.S F G f g (bias n) := by
  have hn' : 2 ≤ n := by omega
  have h0 : (2:ℝ) ≤ n := by exact_mod_cast hn'
  obtain ⟨_,hp,hr⟩ := bias_ok hn'
  obtain ⟨F,G,f,g,hf,hg,eq⟩ := witness (show 65 ≤ n by omega)
  have t := obstruction_of_score (projected A c) (projectedT B d) S
    (colorProjector_complete_family ha c) (colorProjector_complete_transpose hb d)
    (by exact_mod_cast hn) hs V hv hvs
  have pos : 0 < (1-bias n)/((n:ℝ)*(n-1:ℝ)) :=
    div_pos (by linarith) (mul_pos (by linarith) (by linarith))
  refine ⟨F,G,f,g,hf,hg,?_⟩
  rw [frozenWin_eq_score S A B c d _ _ hs ha hb hn' hr,
    frozenWin_eq_score Simplex.S F G f g _ _ Simplex.normal hf hg hn' hr]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (t.trans_eq eq.symm) pos) _

end LW
