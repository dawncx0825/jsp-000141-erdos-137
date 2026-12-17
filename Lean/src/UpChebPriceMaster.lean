import UpChebPriceSettle
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Reading.finite Reading.nonempty Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
variable {E F : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
  [Field F] [NumberField F] [Algebra F E]
  {K : Type} [Field K] [NumberField K] [Algebra K E] {r : 𝓞 F} (hr : r^2=3)
  {a : ℕ} {q : K} {i : FinitePlace K → Fin 12}
  {X Y N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j))
  (A : Arrangement hζ V U fee D)
  (v : FinPlace E) {P : Jets.Prism v.resPrime E}
  (L : GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) → Coordinates (2*N) (Whole m k) → 𝓞 E)
  (o : Option (Whole m k) → ℕ)
local notation "fl" => mixedFlag a r hr (algebraMap K E q) (i ∘ belowPlace (algebraMap K E))
local notation "I₀" => GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))
local notation "Γ" => (I₀) ⊕ Coordinates (2*N) (Whole m k)


open Filter Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}
namespace StageRun
variable (u : StageRun W A o Z G N s top R)
local notation "rx" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L u.c
variable (P₀ : Joint.Common E) (z₀ : Fin 2 → 𝓞 E)
    (s₀ : GraphScale (Whole m k) (Whole m k))
    (T : Finset (FinPlace E))
    (value det bill : FinPlace E → ℝ)
    (radius C ξ ε ε' η err gain₀ det₀ w : ℝ)
local notation "read₀" => Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L
local notation "seen₀" => Run.seen (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L z₀
local notation "pout" => fun j => packet hζ 1 t (U j)
local notation "pins" => fun j => packet hζ 1 t (V j)
open Real

theorem common (S : Signals (Whole m k) E X Y G) (he : u.p.signals = S) :
    ∃ c : Run Z S o N, seen₀ c ∧ c.aux.fee = u.c.aux.fee ∧ read₀ c = read₀ u.c := by
  subst S
  exact ⟨u.c,seen (a:=a) (q:=q) (i:=i) hr L u z₀,rfl,rfl⟩

open Erdos137.Scalar.Frame.Cold.Prior
def Staged (l G y : ℕ) (R : ℝ) : Prop :=
  ∃ (δ : Type) (_ : Fintype δ) (d : δ → Band) (r' : δ → Parts X Y),
    (∑ j, (d j).len) + Fintype.card δ * (log t + 3) ≤ (G:ℝ)^80 ∧
    ∃ᶠ θ : ℝ in atTop, ∃ S : Signals (Whole m k) E X Y G, S.widths hζ V fee D y ∧
    ∃ (Z : Type) (_ : Fintype Z) (τ : ℕ) (b : ℕ → ℕ)
      (_ : ∀ n, NeZero (b n)) (res : ReserveSteps P₀.P τ T S.κ S.scale ξ b)
      (top : Option (Whole m k) → ℝ)
      (u : ∀ j : Fin (τ+1), StageRun P₀.P A o Z G N (b j) top R),
      (∀ j, (u j).p.signals = S) ∧ Pace o top R w ∧
      (∀ j : Fin (τ+1), b j * (Carry.support T)^l ∣ b (j.val+res.a)) ∧
      (∀ j : Fin (τ+1), log (b j) ≤ radius * (G:ℝ)^40) ∧
      (∀ j : Fin (τ+1), ∀ v : FinPlace E, v ∉ T → v.abv (b j) = 1) ∧
      (∀ j, Nonempty ((u j).Budget C)) ∧
      (∀ j, Nonempty (u j).Input) ∧
      (∀ j, Nonempty (OldLayout hζ V U fee D A d r' θ (u j).p)) ∧
      (∀ j, ∀ v ∈ T, res.gap j v = (u j).gap (b (j.val+res.a)) v) ∧
      (∀ v ∈ T, (𝔼 j, cold (a:=a) (q:=q) (i:=i) hr L (u j) v) ≤ bill v + ε') ∧
      (∀ j, S.κ*(u j).c.aux.fee ≤ err/4*S.scale) ∧
      let pred := predict (2*N) (Module.finrank ℚ E) (Trace.profile X) pout s₀
      let d := reduced (2*N) (Module.finrank ℚ E) (Trace.profile X) pout top
      (𝔼 j, (read₀ (u j).c).change P₀.P) ≤
        (𝔼 j : Fin (τ+1), (pred (S.widthMean-log (b j)) d -
          pred (S.widthMean-log (b j)) top)) + err
variable {T value det bill radius C ξ ε ε' η err gain₀ det₀}
variable {K₁ : Type} [Field K₁] [NumberField K₁] [IsGalois ℚ K₁] [Algebra K₁ E]
  (hm : M.Prime) (hg : IntermediateField.adjoin K₁ ({ζ} : Set E) = ⊤) (hu : Up.good K₁ M)
set_option maxHeartbeats 3000000 in
include hm hg hu in
theorem master (hT : baseSupport E a ⊆ T) (hsupp : costSet E M 1 t ⊆ T)
    (hξ : 0 < ξ) (hη : 0 < η)
    (hv : gain₀ ≤ ∑ v ∈ T, v.place.weight * value v)
    (hd : graphDet det₀ pins s₀ = ∑ v ∈ T, v.place.weight * det v)
    (hb : (∑ v ∈ T, v.place.weight * bill v) = s₀.flags)
    (hε : (∑ v ∈ T, v.place.weight) * ε' ≤ ξ)
    (herr : (∑ v ∈ T, v.place.weight) * (ε+η) + 3*ξ ≤ err)
    (h : ∀ v ∈ T, ∃ P : Jets.Prism v.resPrime E, P.Lifts ∧
      LocalBatch v X V U (fl v) L Sum.inl o P A.m (value v - det v - ε))
    (hz₀ : ∀ i σ u, 0 < u → u < 1 → (V i σ).eval u = 0)
    (hc : ∀ i g y, 0 < y → (cutVal t g y (V i) : ℝ) = observe t (V i) g y)
    (hstage : ∀ w : ℝ, 1 ≤ w → ∃ R : ℝ, ∀ l : ℕ, ∃ y : ℕ, ∃ᶠ G : ℕ in atTop,
      Staged (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L P₀ s₀ T bill radius C ξ ε' err w l G y R) :
    charge_trials (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L o P₀ z₀ s₀ det₀ gain₀ err := by
  obtain ⟨w,hw,ht⟩ := uniform (a:=a) (q:=q) (i:=i) (o:=o) (A:=A)
    hr L hm hg hu T (fun v => value v - det v - ε) h hz₀ hc radius C η hη
  obtain ⟨R,hh⟩ := hstage w hw
  obtain ⟨l,hl⟩ := ht R
  obtain ⟨y,hy⟩ := hh l
  have hh' := settled (a:=a) (q:=q) (i:=i) (o:=o) (A:=A) hr L T C ξ hT hξ
  refine ⟨y,(hy.and_eventually (hl.and hh')).mono ?_⟩
  rintro G ⟨⟨δ,_,d,r',hd',hs'⟩,hpaid,hold⟩
  obtain ⟨θ,⟨S,hS,Z,_,τ,b,hb',res,top,u,he,hp,hshift,hlog,hunit,home,inputs,hx,hres,hcold,
    haux,hrun⟩,hset⟩ := (hs'.and_eventually (hold d r' hd')).exists
  choose c hseen hfee hread using fun j =>
    common (a:=a) (q:=q) (i:=i) hr L (u j) z₀ S (he j)
  refine ⟨S,hS,Z,inferInstance,τ,c,top,b,hseen,fun j => ?_,?_,?_⟩
  · rw [hfee]
    exact haux j
  · simp only [hread]
    exact hrun
  rw [funext hread]
  obtain ⟨B,hB⟩ := bills (a:=a) (q:=q) (i:=i) hr L value det bill hpaid hset hsupp
    hv hd hb hε herr S b res u he hp hshift hlog hunit home inputs hx hres hcold
  exact ⟨B,hT.trans (subset_of_eq hB.symm)⟩
end StageRun
end
end Erdos137.Price
#print axioms Erdos137.Price.StageRun.master
