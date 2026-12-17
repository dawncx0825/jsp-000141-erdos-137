import GeomOrdinary

/- One empty row immediately before each column starts is sufficient
   for the rectangular grid. The two first edges have the same nominal
   frequency. Their cumulative score at the first occupied row is
   unchanged, and their combined correction does not depend on how
   the initial radius is divided. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone WindowPrice Sensor Finset
open scoped Classical BigOperators
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ} (P : Mux K A J D N)

def prepend (a : ℝ) (x : Fin (N+1) → ℝ) : Fin (N+2) → ℝ := Fin.cases (motive := fun _ => ℝ) a x

theorem pre_sum (a : ℝ) (x : Fin (N+1) → ℝ) (j : Fin (N+1)) :
    (∑ k ∈ Iic j.succ, increment (prepend a x) k) = x j := by
  rw [sum_increment,prepend,Fin.cases_succ]

def padded (w : ℝ → D → ℝ) : Routing P where
  ι _ := Fin (N+2)
  slot _ t := t.1.succ
  path _ := Iic
  weight T i := increment (prepend (w T i) (baseScore P 1 T 0 i))
  exactSum T i t := by simp [pre_sum,baseScore,Mux.score]

def combine (R : D → Routing P) : Routing P where
  ι i := (R i).ι i
  slot i := (R i).slot i
  path i := (R i).path i
  weight T i := (R i).weight T i
  exactSum T i t := (R i).exactSum T i t

namespace Prelude

def portion (T a : ℝ) := (T-a-1)/(T-a)
def initial (T : ℝ) (i : D) := portion T (P.start i) * baseScore P 1 T 0 i 0

def route := padded P (initial P)

theorem start_edge (T : ℝ) (i : D) :
    (route P).weight T i (0 : Fin (N+2)) = initial P T i := by
  change increment (prepend (initial P T i) (baseScore P 1 T 0 i)) 0 = _
  simp [increment,prepend]

theorem next_edge (T : ℝ) (i : D) :
    (route P).weight T i (0 : Fin (N+1)).succ =
      baseScore P 1 T 0 i 0 / (T-P.start i) ∨ T = P.start i := by
  by_cases he : T = P.start i
  · exact Or.inr he
  left
  change increment (prepend (initial P T i) (baseScore P 1 T 0 i)) (0 : Fin (N+1)).succ = _
  rw [increment,Fin.cases_succ,Fin.castSucc_zero,prepend,Fin.cases_succ,Fin.cases_zero,
    initial,portion]
  field_simp [sub_ne_zero.mpr he]
  ring

theorem later (T : ℝ) (i : D) (j : Fin N) :
    (route P).weight T i j.succ.succ = increment (baseScore P 1 T 0 i) j.succ := by
  change increment (prepend (initial P T i) (baseScore P 1 T 0 i)) j.succ.succ = _
  rw [increment,increment,Fin.cases_succ,Fin.cases_succ,
    show j.succ.castSucc = j.castSucc.succ by rfl,prepend,Fin.cases_succ,Fin.cases_succ]

theorem portion_bounds {T a : ℝ} (h : a+1 < T) :
    0 < portion T a ∧ portion T a < 1 := by
  unfold portion
  exact ⟨div_pos (by linarith) (by linarith),
    (div_lt_one (by linarith : 0 < T-a)).mpr (by linarith)⟩

theorem prefix_ratio {T a : ℝ} (h : a+1 < T) (v : ℝ) :
    portion T a * v = (T^2-(a+1)*T) * (v / (T^2-a*T)) ∨ T = 0 := by
  by_cases ht : T = 0
  · exact Or.inr ht
  left
  have hn : T-a ≠ 0 := by linarith
  rw [portion,show T^2-a*T = (T-a)*T by ring]
  field_simp
  ring

theorem corrections (a b c d l : ℝ) :
    (a-c)/l + ((b-a)-(d-c))/l = (b-d)/l := by ring

end Prelude
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.padded
#print axioms Erdos137.Relative.Multiplex.combine
#print axioms Erdos137.Relative.Multiplex.Prelude.later
