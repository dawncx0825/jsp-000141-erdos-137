import UpChebPriceTail
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.PrimeSplit Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
  (B : Signals I E X Z G)
variable [IsGalois ℚ E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)
  {v : FinPlace E} {s : ℝ}

def relativeTile (θ : ℝ) (l : Parts X Z) (d : Band) :=
  d.scale (exp θ / portion l) (div_pos (exp_pos _) (portion_pos _))

theorem tile_cancel (θ : ℝ) (l : Parts X Z) (d : Band) (G : ℕ) :
    (padded G (relativeTile θ l d)).scale (portion l * exp (-θ))
      (mul_pos (portion_pos _) (exp_pos _)) = padded G d := by
  have hp := portion_pos l
  have he := exp_pos θ
  have hz := (Calendar.pad G).pos
  ext <;> simp only [relativeTile,padded,Band.lo_scale,Band.hi_scale,exp_neg] <;> field_simp

theorem tile_high (l : Parts X Z) (d : Band) (G : ℕ) :
    Tendsto (fun θ : ℝ => (padded G (relativeTile θ l d)).lo) atTop atTop := by
  simp only [padded,relativeTile,Band.lo_scale]
  exact Tendsto.const_mul_atTop (Calendar.pad G).pos
    ((tendsto_exp_atTop.atTop_div_const (portion_pos l)).atTop_mul_const d.pos)

variable {α : Type} (d : α → Band) (r : α → Parts X Z) (θ : ℝ)
  {N : ℕ} {W : WindowPrice.System E} (p : Assembly W A G N)

structure OldLayout where
  time : p.B.κ = exp (-θ)
  slot : ↥p.old → α
  key : ↥p.old → MarkIndex p.B.J I X Z
  tier : ↥p.old → Fin (batch G)
  σ : ↥p.old → Gal(E/ℚ)
  part : ∀ i, r (slot i) = (key i).2.2
  height : ∀ i : ↥p.old, (p.tracks i).height = p.B.H
  sector : ∀ i : ↥p.old, (p.tracks i).sector = (p.B.C (key i)).I (tier i)
  signal : ∀ i : ↥p.old, (p.tracks i).x = (fun z => σ i • (p.B.C (key i)).signal (tier i) z)
  band : ∀ i : ↥p.old, (p.tracks i).band = padded G (d (slot i))
  volume : ∀ j k,
    (∑ i ∈ (univ.filter (fun i => key i = j)) with tier i = k, (d (slot i)).len) =
      p.B.old j.1 j.2.2
  width : ∀ j : MarkIndex p.B.J I X Z, |p.B.old j.1 j.2.2| ≤ (G:ℝ)^80/2
  count : ∀ j k, 4*(((univ.filter (fun i => key i = j)).filter
      (fun i => tier i = k)).card:ℝ) ≤ (G:ℝ)^80

namespace OldLayout
variable {hζ V U fee D A d r θ p} (L : OldLayout hζ V U fee D A d r θ p)

def atSlot (i : ↥p.old) : Historic p.B :=
  ⟨L.key i,L.tier i,L.σ i,padded G (relativeTile θ (r (L.slot i)) (d (L.slot i)))⟩

theorem realizes (i : ↥p.old) : (L.atSlot i).matchesOld (p.tracks i) := by
  refine ⟨L.height i,L.sector i,L.signal i,?_⟩
  rw [L.band]
  simp only [atSlot,Up.factor,L.part]
  have ha := tile_cancel θ (L.key i).2.2 (d (L.slot i)) G
  refine ha.symm.trans ?_
  ext <;> simp only [Band.lo_scale,Band.hi_scale,L.time]

theorem bounded : historicBounds hζ V U fee D A p L.atSlot := by
  refine measured_of_slots hζ V U fee D A p L.atSlot
    (fun i => relativeTile θ (r (L.slot i)) (d (L.slot i))) (fun _ => rfl) ?_ L.width L.count
  intro j k
  simp only [relativeTile,Band.len_scale]
  exact L.volume j k
end OldLayout
end
end Erdos137.Price
#print axioms Erdos137.Price.OldLayout.bounded
#print axioms Erdos137.Price.OldLayout.realizes

namespace Erdos137.Price
open Erdos137.Taps.Panel Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {E J Z F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  [DecidableEq J] [Fintype J] [Fintype Z]
  [IsGalois F E] {K : Type} [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
  [Algebra K E] [IsScalarTower F K E] {r : 𝓞 F} (hr : r^2=3)
  (hF : Module.finrank ℚ F = 2) {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  (h : StableBase F a q i) {X Y G N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : J → Actual E) (fee : J → ℝ)
  (D : ∀ i, LeafData hζ t X Y (V i) (fee i))
  (A : Arrangement hζ V U fee D)
  {S : Signals J E X Y G}

  (L : GraphIndex J (Coordinates (2*N) J) → Coordinates (2*N) J → 𝓞 E)
  {o : Option J → ℕ} (P : Joint.Common E) (z : Fin 2 → 𝓞 E)



open Filter Real Calendar Erdos137.Scalar.Frame.Cold.Prior
set_option maxHeartbeats 4000000 in
omit [IsGalois F E] [Algebra F K] [IsGalois F K] [IsScalarTower F K E] in
theorem physical_average (C : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ G : ℕ in atTop, ∀ T : Finset (FinPlace E), baseSupport E a ⊆ T →
    ∀ {α : Type} [Fintype α] (d : α → Band) (r : α → Parts X Y),
      (∑ i, (d i).len) + Fintype.card α * (log t + 3) ≤ (G:ℝ)^80 →
    ∀ᶠ θ : ℝ in atTop, ∃ T' : Finset (FinPlace E), Disjoint T T' ∧
    ∀ {Z : Type} [Fintype Z] {k : ℕ} {W : WindowPrice.System E} (b : Parts X Y → ℝ)
      (R : Fin (k+1) → Reading E),
    (∀ j, ∃ (N₀ : ℕ) (_ : NeZero N₀) (p : Assembly W A G N₀)
      (c : Run Z p.signals o N) (d₀ : Z → ℝ)
      (M₁ : Type) (K₁ : Sector) (f : p.signals.S → M₁) (H : ℝ)
      (F₁ : Z → M₁ → GraphIndex J (Coordinates (2*N) J) ⊕ Coordinates (2*N) J → 𝓞 E),
      R j = Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L c ∧
      b = p.B.pastMean ∧ p.B.H = (G:ℝ)^300 ∧
      c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀) ∧
      p.signals.env.Typed K₁ f ∧ 0 ≤ H ∧ (∀ j, c.d j ≤ H) ∧ (∀ j, d₀ j ≤ H) ∧
      (∀ j, boardValues c.B j = F₁ j ∘ f) ∧
      Nonempty (OldLayout hζ V U fee D A d r θ p) ∧ 0 ≤ p.errors + rawSize K₁ f H ∧
      p.ε + p.δ + (p.F.work.join p.Y).err + rawSize K₁ f H ≤ p.B.scale*(C*(G:ℝ)^110)) →
      oldRate hζ V fee D b - ξ ≤ (𝔼 j, lossOn (R j) W T') := by
  filter_upwards [large_average (a:=a) (q:=q) (i:=i) (o:=o) hr hζ V U fee D A L C hξ]
    with G hg T hT α inst d r hcap
  let w i := (d i).len + 2*eps G
  obtain ⟨y,hy⟩ := hg T hT (univ.image w)
  have he : ∀ᶠ θ : ℝ in atTop, ∀ i, y ≤ (padded G (relativeTile θ (r i) (d i))).lo :=
    eventually_all.mpr fun i => (tile_high (r i) (d i) G).eventually (eventually_ge_atTop y)
  filter_upwards [he] with θ hθ
  let z i := relativeTile θ (r i) (d i)
  have hb := padded_capacity univ z G t (by simpa only [z,relativeTile,Band.len_scale,card_univ] using hcap)
  obtain ⟨T',hd,hpay⟩ := hy univ (fun i => padded G (z i)) (fun i _ => hθ i) hb
  refine ⟨T',hd,?_⟩
  intro Z _ k W b R hw
  apply hpay (Z:=Z)
  intro j
  obtain ⟨N₀,hN,p,c,d₀,M₁,K₁,f,H,F₁,hr',h₀,hh,he',hf,h₁,h₂,h₃,hF₁,⟨x⟩,hp,her⟩ := hw j
  refine ⟨N₀,hN,p,c,d₀,M₁,K₁,f,H,F₁,x.atSlot,hr',h₀,hh,he',hf,h₁,h₂,h₃,hF₁,
    x.realizes,fun i => ⟨?_,x.slot i,mem_univ _,rfl⟩,x.bounded,hp,her⟩
  exact mem_image.mpr ⟨x.slot i,mem_univ _,by simp only [w,OldLayout.atSlot,padded_len,
    relativeTile,Band.len_scale]⟩
end
end Erdos137.Price
#print axioms Erdos137.Price.physical_average

namespace Erdos137.PrimeSplit
open Real Filter Finset
theorem CanPlace.late {I : Type} {p : I → Nat.Primes} {S : Finset I}
    {ε B : ℝ} (h : CanPlace S p ε B) {P : ℝ → Prop} (hp : ∀ᶠ θ : ℝ in atTop, P θ)
    (x : I → ℝ) :
    ∀ᶠ a : ℝ in atTop, ∃ θ : ℝ, θ ∈ Set.Icc a (a+B) ∧ P θ ∧
      ∀ i ∈ S, Hits (log (p i).val) ε (-θ-x i) := by
  obtain ⟨a₀,ha⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop a₀] with a ha'
  obtain ⟨θ,hθ,hθ',hh⟩ := h.next (fun i => -x i) a
  refine ⟨θ,⟨hθ,hθ'⟩,ha θ (ha'.trans hθ),?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := hh i hi
  refine ⟨-j,?_⟩
  rw [Int.cast_neg,show -θ-x i - - (j:ℝ)*log (p i).val =
    -(θ - -x i - j*log (p i).val) by ring,abs_neg]
  exact hj
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.CanPlace.late
