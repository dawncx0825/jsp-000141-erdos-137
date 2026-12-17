import UpBoxes
import UpBoxesLocal

namespace Erdos137.Up
open NumberField Real Filter Finset OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal Erdos364.Relative
open NeutralSubstitution (Row Box)
open scoped Classical
noncomputable section
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra F K]
  (φ : Gal(K/ℚ)) (D : Band) (S T : Finset (FinPlace K))
  (fl : FinPlace K → Erdos364.Relative.Flag F) (y : FinPlace K → K) (n : FinPlace K → ℕ)

def localBoxes (v : FinPlace K) : Box K :=
  if v ∈ S then Neutral.flagBox φ (fl v) D
  else if v ∈ T then resonance v (y v) (n v) else Box.std

variable (hdis : Disjoint S T)
local notation "B" => localBoxes φ D S T fl y n

theorem local_unit (hy : ∀ v ∈ T, v.abv (y v) ≤ 1) : ∀ v, GoodAt (B v) v := by
  intro v
  unfold localBoxes
  split
  · apply good_flag
  · split
    · exact good_resonance _ _ _ (hy _ ‹_›)
    · exact good_std _

theorem local_exact (v : FinPlace K) (h : v ∉ S) : (B v).Exact v := by
  rw [localBoxes,ite_eq_right h]
  split
  · exact exact_resonance v (y v) (n v)
  · exact exact_std _

def poleLog (v : FinPlace K) := (n v:ℝ) * log v.resPrime.val

def flagLine (x : Row K) (v : FinPlace K) :=
  if lineTest ((Neutral.flagBox φ (fl v) D).b 0) x = 0 then (fl v).w else 0

def poleLine (x : Row K) (v : FinPlace K) :=
  if x 0*y v = x 1 then poleLog n v else 0

include hdis in
theorem box_sum (f : FinPlace K → Box K → ℝ) :
    weighted (S ∪ T) (fun v => f v (B v)) =
      weighted S (fun v => f v (Neutral.flagBox φ (fl v) D)) +
      weighted T (fun v => f v (resonance v (y v) (n v))) := by
  rw [weighted,sum_union hdis,weighted,weighted]
  congr 1
  · exact sum_congr rfl fun v hv => by rw [localBoxes,ite_eq_left hv]
  · exact sum_congr rfl fun v hv => by
      rw [localBoxes,ite_eq_right (disjoint_right.mp hdis hv),ite_eq_left hv]

include hdis in
theorem box_vol :
    weighted (S ∪ T) (fun v => (B v).vol) =
      (D.lo-D.hi)/2*weighted S (fun v => (fl v).w) + weighted T (poleLog n) := by
  rw [box_sum φ D S T fl y n hdis (fun _ b => b.vol)]
  simp only [Neutral.flagBox,Neutral.flagRate,zero_ne_one,one_ne_zero,ite_false,ite_true,weighted,poleLog,resonance,Box.vol,Fin.sum_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one,add_zero,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

include hdis in
theorem box_top :
    weighted (S ∪ T) (fun v => (B v).w 0) =
      D.lo/2*weighted S (fun v => (fl v).w) + weighted T (poleLog n) := by
  rw [box_sum φ D S T fl y n hdis (fun _ b => b.w 0)]
  apply congrArg₂ (· + ·) _ rfl
  rw [weighted,weighted,mul_sum]
  exact sum_congr rfl fun v _ => by simp [Neutral.flagBox,Neutral.flagRate]; ring

include hdis in
theorem box_line (x : Row K) :
    weighted (S ∪ T) (fun v => lineCost (B v) x) =
      (-D.hi)/2*weighted S (fun v => (fl v).w) +
      (D.lo+D.hi)/2*weighted S (flagLine φ D fl x) +
      weighted T (poleLine y n x) := by
  rw [box_sum φ D S T fl y n hdis (fun _ b => lineCost b x)]
  apply congrArg₂ (· + ·)
  · simp only [weighted,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold lineCost flagLine
    split <;> simp [Neutral.flagBox,Neutral.flagRate] <;> ring
  · refine sum_congr rfl fun v _ => ?_
    simp only [lineCost,poleLine,lineTest_apply,resonance,poleLog,Matrix.cons_val_zero,
      Matrix.cons_val_one,one_mul,sub_eq_zero]
    rw [mul_comm (y v),eq_comm (a:=x 1)]

end
end Erdos137.Up
#print axioms Erdos137.Up.local_unit
#print axioms Erdos137.Up.local_exact
#print axioms Erdos137.Up.box_vol
#print axioms Erdos137.Up.box_top
#print axioms Erdos137.Up.box_line
