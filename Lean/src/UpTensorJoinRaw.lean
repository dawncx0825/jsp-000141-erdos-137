import UpTensorJoinMid
namespace Erdos137.Calibration.Edge.Joint
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone NumberField Finset Jets Profile
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Output
open scoped Classical BigOperators
noncomputable section
variable {K Λ σ : Type} [Field K] [NumberField K] {G n b : ℕ} {J : Sector}
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar Erdos137.Price
namespace Plan
variable {top ρ : ℝ} (L : Plan K σ G n b top)
    (k : Λ → ℕ) (base : History G σ → ℝ)
    [Profiles] [IsGalois ℚ K] [NeZero b] [NeZero n] (W : WindowPrice.System K)

set_option maxHeartbeats 1200000 in
omit [NeZero b] [NeZero n] [IsGalois ℚ K] [Profiles] in
theorem pure (a : History G σ) (l : Λ) : ((L.family k base a).T l).Pure := by
  let u := L.tape a
  let hx := Alphabet.typedBefore L.S u.f u.typed L.p L.hs
  exact bill_pure (L.F.run hx) (modrow L.c L.hc (k l) top)
    (∑ b, mark ((u.typed (u.key b)).post (fun y => u.act b • y)) (u.bands b) (u.top b))
    (by simp [Prior.mark,Test.Pure,Win.marker])

variable {α β : Type} {B cap : ℝ} (C : Menu K α β σ G n) (s : SweepScale C k B top cap)

structure Input (a : History G σ) where
  X : (Fin G → Fin n) → Type
  [fin : ∀ j, Fintype (X j)]
  [ne : ∀ j, Nonempty (X j)]
  e : (L.snapshot a).Ω ≃ ∀ j, X j
  z : Fin b → ∀ j, X j → 𝓞 K
  value : ∀ u j x, (L.snapshot a).value x j u = z u j (e x j)
  small : ∀ u (τ : K →+* ℂ) j t, ‖τ (z u j t)‖ ≤
    size (m:=fun _ : Fin G => n) C.r (C.scale a) τ j / 2
  emits : ∀ l κ, 0 < κ → ∀ U : ScaledModel s.v κ, ∀ V : World U.series, ∀ x,
    V.Sees (((L.family k base a).T l).read U) x → ∀ u, ∀ t ∈ Set.Icc 0 top, ∀ q ∈ C.R.U,
      ∀ r ∈ C.R.slots q, ∀ j : Fin G → Fin n, 0 < (C.ledger a).q q r (j (C.R.pos q)) →
      Cold.Emits U V (C.R.τ q r) (L.c u).J
        (Cold.physical s.v.resPrime (C.R.shift q) (C.R.D q r))
        ((C.ledger a).q q r (j (C.R.pos q))) t
        (fun t w => (L.snapshot a).value (x t w) j u)

attribute [instance] Input.fin Input.ne

set_option maxHeartbeats 1800000 in
def raw (a : History G σ) (hm : ∀ u, (L.c u).J.mass = L.ω)
    (I : L.Input k base C s a) :
    RawPacket C k (L.family k base) s a where
  pure := L.pure k base a
  mass := hm
  pos := L.pos
  X := I.X
  e := I.e
  z := I.z
  value := fun u j x => (single _ u j x).trans (I.value u j x)
  small := I.small
  emits := by
    intro l κ hk U V x hx u t ht q hq r hr j hj
    have e := I.emits l κ hk U V x hx u t ht q hq r hr j hj
    change Cold.Emits _ _ _ _ _ _ _ (fun t w => datum (m:=fun _ : Fin G => n) (form (L.snapshot a) u) j (x t w))
    rw [show datum (m:=fun _ : Fin G => n) (form (L.snapshot a) u) j = (fun t => (L.snapshot a).value t j u) from funext (single _ u j)]
    exact e
  taps := by
    intro l κ hk U V x hx u j
    exact Packets.prefix_taps (L.family k base a) l U top (k l)
      (shape L.c L.hc (L.snapshot a) k top L.ω _ l) V x hx u j
end Plan
end
end Erdos137.Calibration.Edge.Joint
open Erdos137.Calibration.Edge.Joint
#print axioms Plan.pure
#print axioms Plan.raw
