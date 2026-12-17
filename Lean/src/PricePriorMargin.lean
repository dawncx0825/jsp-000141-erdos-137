import PricePriorGain
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.Scalar.Frame.Cold.Prior
variable {E X : Type} [Field E] [NumberField E] [Finite X] [Nonempty X] {A : Env X}
  (a : Track E A) (D : Band) (G : ℕ)

def margin (a : Track E A) (D : Band) := a.sector.mass * a.height * (a.band.len - D.len)

def enlarged (a : Track E A) (D : Band) (G : ℕ) :=
  0 ≤ a.height ∧ a.band.lo = (pad G).z * D.lo ∧ a.band.hi = D.hi / (pad G).z

def trim (a : Track E A) (D : Band) : Track E A := {a with band := D}

omit [NumberField E] [Finite X] [Nonempty X] in
theorem margin_cost (h : enlarged a D G) :
    margin a D = a.sector.mass * (2 * eps G * a.height) := by
  rw [margin,Band.len_eq,Band.len_eq,h.2.1,h.2.2,log_div D.hi_pos.ne' (pad G).pos.ne',
    log_mul (pad G).pos.ne' D.pos.ne',show log (pad G).z = -eps G by simp [Calendar.pad]]
  ring

theorem enlarged_cost (v : FinPlace E) (h : enlarged a D G) :
    WarmUB v 0 a.old (trim a D).old (margin a D) := by
  rw [margin_cost a D G h]
  intro L
  have hu := (cold_extra a.typed v D h.1 G).above (trim a D).old
  rw [add_zero] at hu
  refine (hu L).mono (Read.le_iff.mpr fun W y hy => ?_) le_rfl
  have ha := hy.assigns
  simp only [Track.old,trim,mark,Padding.extra,Test.read_add,World.sees_sup,Test.read_win,
    Win.sees_read,ha,true_and,Win.slope_one (w:=Win.marker _ _ _) rfl,Band.lid_zero] at hy ⊢
  let g : Option Bool → Band := fun i => match i with
    | none => D
    | some false => (pad G).left D
    | some true => (pad G).right D
  refine realizes_cover (S:=univ) a.band g ?_ ?_
  · intro r hr
    rw [Band.mem_iff,h.2.1,h.2.2,← (pad G).coverage D r] at hr
    rcases hr with h|h|h
    · exact ⟨some false,mem_univ _,h⟩
    · exact ⟨none,mem_univ _,h⟩
    exact ⟨some true,mem_univ _,h⟩
  intro i _
  rcases i with _|(_|_)
  · exact hy.1
  · exact hy.2.1
  · exact hy.2.2

end
end Erdos137.Price
#print axioms Erdos137.Price.enlarged_cost
