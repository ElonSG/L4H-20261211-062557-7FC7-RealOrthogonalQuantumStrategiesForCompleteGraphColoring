import Mathlib

noncomputable section
namespace LW
open Matrix
variable {a b c : ℕ}
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℂ
def Pr (A : Mat a a) := Aᴴ = A ∧ A * A = A
def ip (X Y : Mat a b) : ℝ := (Xᴴ * Y).trace.re
def q (X : Mat a b) : ℝ := ip X X

lemma ip_formula (X Y : Mat a b) :
    ip X Y = ∑ i, ∑ j, (star (X i j) * Y i j).re := by
  rw [Finset.sum_comm]
  simp [ip, trace, mul_apply, Complex.re_sum]

lemma formula (X : Mat a b) : q X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  rw [q,ip_formula]
  simp [Complex.normSq_apply]

lemma nn (X : Mat a b) : 0 ≤ q X := by
  rw [formula]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma qadj (X : Mat a b) : q Xᴴ = q X := by
  rw [q, ip,conjTranspose_conjTranspose, trace_mul_comm]; rfl

lemma flip (X Y : Mat a b) : ip X Y = ip Y X := by
  unfold ip
  have h := trace_conjTranspose (Xᴴ * Y)
  rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
  rw [h]; simp

lemma plus (X Y Z : Mat a b) : ip X (Y+Z) = ip X Y + ip X Z := by
  simp [ip,Matrix.mul_add]
lemma minus (X Y Z : Mat a b) : ip X (Y-Z) = ip X Y - ip X Z := by
  simp [ip,Matrix.mul_sub]
lemma sc (X Y : Mat a b) (t : ℝ) : ip X (t • Y) = t * ip X Y := by
  simp [ip, Matrix.mul_smul,trace_smul,Complex.real_smul]
lemma plusL (X Y Z : Mat a b) : ip (X+Y) Z = ip X Z + ip Y Z := by
  rw [flip,plus,flip Z X,flip Z Y]
lemma minusL (X Y Z : Mat a b) : ip (X-Y) Z = ip X Z - ip Y Z := by
  rw [flip,minus,flip Z X,flip Z Y]
lemma scL (X Y : Mat a b) (t : ℝ) : ip (t • X) Y = t * ip X Y := by
  rw [flip,sc,flip]
lemma ips {ι : Type} [Fintype ι] (X : Mat a b) (Y : ι → Mat a b) :
    ip X (∑ i, Y i) = ∑ i, ip X (Y i) := by
  simp only [ip,Matrix.mul_sum,trace_sum,Complex.re_sum]

lemma left {A : Mat a a} (ha : Aᴴ = A) (X Y : Mat a b) : ip (A*X) Y = ip X (A*Y) := by
  simp only [ip,conjTranspose_mul,ha,Matrix.mul_assoc]
lemma right {B : Mat b b} (hb : Bᴴ = B) (X Y : Mat a b) : ip (X*B) Y = ip X (Y*B) := by
  unfold ip
  rw [conjTranspose_mul,hb,Matrix.mul_assoc,trace_mul_comm B,Matrix.mul_assoc]

lemma qL {A : Mat a a} (ha : Pr A) (X : Mat a b) : q (A*X) = ip X (A*X) := by
  rw [q,left ha.1,← Matrix.mul_assoc,ha.2]
lemma qR {B : Mat b b} (hb : Pr B) (X : Mat a b) : q (X*B) = ip X (X*B) := by
  rw [q,right hb.1,Matrix.mul_assoc,hb.2]
lemma qLR {A : Mat a a} {B : Mat b b} (ha : Pr A) (hb : Pr B) (X : Mat a b) :
    q (A*X*B) = ip X (A*X*B) := by
  rw [qR hb,left ha.1,← Matrix.mul_assoc A,← Matrix.mul_assoc A,ha.2]

lemma qadd (X Y : Mat a b) : q (X+Y) = q X + q Y + 2*ip X Y := by
  rw [q,plusL,plus,plus,flip Y X,q,q]; ring
lemma qsub (X Y : Mat a b) : q (X-Y) = q X + q Y - 2*ip X Y := by
  rw [q,minusL,minus,minus,flip Y X,q,q]; ring
lemma qscale (t : ℝ) (X : Mat a b) : q (t • X) = t^2*q X := by
  rw [q,scL,sc,q]; ring
lemma qsub_le (X Y : Mat a b) : q (X-Y) ≤ 2*(q X+q Y) := by
  linarith [qsub X Y,qadd X Y,nn (X+Y)]
lemma qtriple (X Y Z : Mat a b) : q (X+Y+Z) ≤ 3*(q X+q Y+q Z) := by
  rw [qadd,qadd,plusL]
  linarith [qsub X Y,nn (X-Y),qsub X Z,nn (X-Z),qsub Y Z,nn (Y-Z)]

/-- The square-completion argument used in DF5C, in rectangular coordinates. -/
lemma split_gap {A : Mat a a} {B : Mat b b} (ha : Pr A) (hb : Pr B) (U V : Mat a b) :
    q (A*U-V*B) + q (A*(U+V)*B) ≤ 2*(q (A*U)+q (V*B)) := by
  let W := A*(U+V)*B
  have aw : A*W = W := by unfold W; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,ha.2]
  have wb : W*B = W := by unfold W; rw [Matrix.mul_assoc,hb.2]
  have h := nn (A*U+V*B-W)
  rw [qsub,plusL,left ha.1,right hb.1,aw,wb,← plusL, qadd] at h
  have e : q W = ip (U+V) W := qLR ha hb _
  change q (A*U-V*B)+q W ≤ _
  rw [qsub]; linarith

end LW
