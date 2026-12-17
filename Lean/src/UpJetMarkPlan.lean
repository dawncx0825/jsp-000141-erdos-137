import UpJetMarkOrders
namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Up OAI.NumberTheory.Beal Erdos137.Scalar.Frame
open Erdos137.Scalar.Frame.Polar Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))
set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card ((I₀) ⊕ C₀)
local notation "r₂" => (rk+rk)
local notation "r₄" => (r₂+r₂)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N:=Coordinates n J) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E:ℝ)

variable (D₀ : ℝ) (J₀ : Grid G σ t)
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)

local notation "C" => marked A e D₀ J₀ r hr

open OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Transcendence.Arith Real
open Erdos137.Calibration.Edge.Joint

variable {Λ : Type} {b : ℕ} {top B cap : ℝ}
local notation "band₀" => fun (x : ↥A.m.s) (l : Parts X Z) (y : ℝ) =>
  (A.m.band x).scale (portion l * exp y) (mul_pos (portion_pos l) (exp_pos y))

set_option maxHeartbeats 2400000 in
/-- Every positive order is accounted for by precisely those leaves
that are active in the chosen mesh cell. All other word coordinates
and every unselected history entry impose no condition. -/
theorem grid_marks (L : Plan E σ G r₄ b top)
    (k : Λ → ℕ) (s : SweepScale C k B top cap)
    (f : Parts X Z ↪ L.P) (hf : ∀ l, f l ∈ L.T)
    (hweight : ∀ l, L.weight (f l) = portion l)
    (hw : ∀ l, 0 < L.weight l)
    (hd : L.d = 0) (he : L.e < 1)
    (hm : ∀ l d, L.weight l = 1/(2:ℝ)^d →
      (Calendar.pad G).z ≤ (1-L.e)^d ∧ levelTop top d ≤ L.t)
    (x : Fin G × σ → ℝ)
    (hx : ∀ q, (s.v.resPrime.val:ℝ)^(J₀.shift q)*(J₀.band q).lo = exp (x q))
    (fresh : ∀ q : Fin G × σ, ∀ j : Fin G → Fin r₄,
      ∀ (u : Fin rk) (l : J), j q.1 = (u.castAdd rk).castAdd r₂ → e u = .inl (.inl l) →
      ∀ (a : slots₀) (y : Parts X Z), a.2 ∈ A.m.active ((D l).V y) a.1 →
      ∀ i z, ∃ v ∈ L.ds q.1 q.2,
        v.offers (L.p j (f y) i) a.1 (slice3 G ((band₀) a.2 y (x q)) z))
    (h : History G σ) : L.AllMarks k C s h := by
  intro q _ a _ j hi
  change 0 < ((C).ledger h).q q a (j q.1) at hi
  obtain ⟨hs,hq⟩ := on_history A e D₀ J₀ r hr h q a _ hi
  rw [hq] at hi
  obtain ⟨u,l,hu,hl,ho⟩ := live_letter A e a _ hi
  let R : Parts X Z → Prop := fun y => a.2 ∈ A.m.active ((D l).V y) a.1
  let D' := (A.m.band a.2).scale (J₀.band q).lo (J₀.band q).pos
  change Nonempty (L.Cover h j a.1⁻¹ (Cold.physical s.v.resPrime (J₀.shift q) D')
    (((C).ledger h).q q a (j q.1)))
  refine ⟨⟨fun z => ∃ y, R y ∧ f y = z, Calendar.pad G, A.m.band a.2, exp (x q),
    exp_pos _,hd,he,hw,hm,?_,?_,?_⟩⟩
  · refine (count_image f L.T hf R).trans (Eq.trans ?_ (ho.symm.trans hq.symm))
    unfold Arrangement.orders
    apply congrArg Finset.card
    ext i
    simp only [mem_filter,R]
  · simp only [Cold.physical,D',Band.scale_scale,hx]
  rintro _ ⟨y,hy,rfl⟩ i
  rw [inv_inv]
  apply L.seen_of_pass h q.1 q.2 hs
  intro z
  have hband : (A.m.band a.2).scale (L.weight (f y) * exp (x q))
      (mul_pos (hw (f y)) (exp_pos _)) = (band₀) a.2 y (x q) := by
    ext <;> simp only [Band.lo_scale,Band.hi_scale,hweight]
  rw [hband]
  exact fresh q j u l hu hl a y hy i z

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.grid_marks
