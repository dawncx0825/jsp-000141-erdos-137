import UpChebPriceFinish
import UpChebPriceDebit
import UpReserveExact
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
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



open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Prior OAI.NumberTheory.Beal.Jets
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}
theorem choose_pace {J : Type} [Fintype J] (o : Option J → ℕ) {w : ℝ} (hw : 0 ≤ w) :
    ∃ (top : Option J → ℝ) (R : ℝ), Pace o top R w := by
  let C : ℕ := ∑ j, o j
  have hb (i : Option J) : (o i:ℝ) ≤ C := by
    exact_mod_cast (Finset.single_le_sum (f:=o) (fun _ _ => Nat.zero_le _) (mem_univ i))
  refine ⟨fun j => 3*w*((C:ℝ)+1-o j),3*w*((C:ℝ)+2),hw,?_,?_,?_⟩
  · intro i
    exact le_mul_of_one_le_right (by positivity) (by linarith only [hb i])
  · intro i
    nlinarith only [mul_nonneg hw (Nat.cast_nonneg (α:=ℝ) (o i))]
  · intro i j h
    have he : (o i:ℝ)+1 ≤ o j := by exact_mod_cast (Nat.succ_le_of_lt h)
    nlinarith only [mul_le_mul_of_nonneg_left he hw]

omit [IsGalois ℚ E] [IsTotallyComplex E] [NumberField E] [Algebra F E] in
theorem choose_pace_all {J : Type} [Fintype J] (o : Option J → ℕ)
    (T : Finset (FinPlace E)) (f : FinPlace E → Flag F) (n : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    ∃ (c : ℝ) (top : Option J → ℝ) (R : ℝ), w ≤ c ∧
      (∀ v ∈ T, (n:ℝ)/2*(f v).w ≤ c) ∧ Pace o top R c ∧ Pace o top R w ∧ Pace o top R 1 := by
  let d := fun v => (n:ℝ)/2*(f v).w
  have hn (v) : 0 ≤ d v := mul_nonneg (by positivity) (f v).w_nonneg
  let c := w + ∑ v ∈ T, d v
  have hw₀ := zero_le_one.trans hw
  have hc : w ≤ c := le_add_of_nonneg_right (sum_nonneg fun v _ => hn v)
  obtain ⟨top,R,h⟩ := choose_pace o (hw₀.trans hc)
  exact ⟨c,top,R,hc,fun v hv => (single_le_sum (f:=d) (fun i _ => hn i) hv).trans
    (le_add_of_nonneg_left hw₀),h,h.mono hw₀ hc,h.mono zero_le_one (hw.trans hc)⟩

namespace StageRun
variable (u : StageRun W A o Z G N s top R)

omit [IsTotallyComplex E] in
theorem main_mod (x y : u.p.signals.S) (he : u.p.xmod x.1 = u.p.xmod y.1)
    (j : Z) (l : Whole m k) :
    modO s (boardValues u.B j x (.inl (.inl l))) =
      modO s (boardValues u.B j y (.inl (.inl l))) := by
  change modO s (u.B.Φ j (graphBasis (.inl l)) x) = modO s (u.B.Φ j (graphBasis (.inl l)) y)
  rw [u.mixes]
  unfold mix
  rw [map_sum,map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_mul,map_mul]
  exact congrArg (modO s (u.b j l b) * ·) (congrFun he ((b.1,l),b.2))

variable {ρ : Type} [Fintype ρ] {a₁ : u.p.Y₁ → ρ → 𝓞 E} {J : Sector}
    (ha₁ : u.p.A₁.Typed J a₁)

set_option maxHeartbeats 1400000 in
def mod_input [NeZero s]
    (ht : u.p.U₁ = tray ha₁ s u.p.T)
    (hside : ∀ x y : u.p.signals.S, (∀ k, modO s (a₁ x.2 k) = modO s (a₁ y.2 k)) →
      ∀ (j : Z) (l : Γ), (∀ i, l ≠ .inl (.inl i)) →
      modO s (boardValues u.B j x l) = modO s (boardValues u.B j y l)) :
    u.Input where
  Q := ρ → ModO E s
  code := fun x k => modO s (a₁ x k)
  const := by
    intro x y hx hy j l
    by_cases h : ∃ i, l = .inl (.inl i)
    · obtain ⟨i,rfl⟩ := h
      exact u.main_mod x y hx j i
    exact hside x y (congrFun hy) j l (not_exists.mp h)
  tap := by
    intro v L₀
    rw [ht]
    exact prefix_le ha₁

set_option maxHeartbeats 1200000 in
def literal_input [NeZero s]
    (ht : u.p.U₁ = tray ha₁ s u.p.T)
    (side : Z → Γ → ρ)
    (hs : ∀ (x : u.p.signals.S) (j : Z) (l : Γ), (∀ i, l ≠ .inl (.inl i)) →
      boardValues u.B j x l = a₁ x.2 (side j l)) : u.Input :=
  u.mod_input ha₁ ht fun x y h j l hl => by rw [hs x j l hl,hs y j l hl,h]

end StageRun
omit [IsTotallyComplex E] [IsGalois ℚ E] [NumberField E] in
theorem tray_taps {ι Y : Type} [Fintype ι] [Finite Y] [Nonempty Y]
    {F : Env Y} {J : Sector} {f : Y → ι → 𝓞 E} (hf : F.Typed J f) (n : ℕ) (H : ℝ) :
    (tray hf n H).Taps := by simp [tray,Test.Taps]


namespace Sheet
variable (S : Sheet A G)
  (Y₀ : Stage E S.fleet.work.env) (h₀ : Y₀.Flat)
  {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁)
set_option quotPrecheck false
local notation "S₀" => extraSignals S.B S.fleet Y₀ h₀ A₁

omit [IsTotallyComplex E] in
theorem widths (y : ℕ) (h : S.B.widths hζ V fee D y) : (S₀).widths hζ V fee D y := h

structure SharedBoard (N : ℕ) (o : Option (Whole m k) → ℕ)
    (top : Option (Whole m k) → ℝ) (R : ℝ) (Z : Type) [Fintype Z] where
  B : Board (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) (Whole m k) Z E
    (S₀).env (2*N)
  active : ∀ j v, (S₀).env.Typed (B.c j).J (B.Φ j v)
  d : Z → ℝ
  near : ∀ j l, B.top j l = d j + top l
  pos : ∀ j, 0 ≤ d j
  cap : ∀ j, d j + R ≤ (G:ℝ)^250
  pace : Pace o top R 1
  places : Finset (FinPlace E)
  positive : 0 < G
  aligned : ∀ j, (B.c j).J = S.J
  mass : (∑ j, (B.c j).J.mass) = (S₀).scale
  b : Z → Whole m k → S.B.J × Fin (Calendar.batch G) → 𝓞 E
  mixes : ∀ j l, B.Φ j (graphBasis (.inl l)) =
    mix S.B S.fleet (extraStage S.B S.fleet Y₀ A₁) l (b j l)
  Y₂ : Type
  [finY₂ : Finite Y₂]
  [neY₂ : Nonempty Y₂]
  A₂ : Env Y₂
  base : Test E A₂
  pure : base.Pure
  z : Z → Y₂ → (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕
    Coordinates (2*N) (Whole m k)) → 𝓞 E
  reserve_active : ∀ j, A₂.Typed (B.c j).J (z j)
attribute [instance] SharedBoard.finY₂ SharedBoard.neY₂

variable (B : S.SharedBoard Y₀ h₀ A₁ N o top R Z)
    (seed : S.Seed W s) (U₁ : Test E A₁) (hU₁ : U₁.Pure)

set_option maxHeartbeats 1600000 in
def stage : StageRun W A o Z G N s top R where
  p := S.assemble seed Y₀ h₀ A₁ U₁ hU₁
  B := B.B
  ht := fun j l => (B.active j (graphBasis l)).mono (B.B.c j).le
  d := B.d
  near := B.near
  pos := B.pos
  cap := B.cap
  pace := B.pace
  places := B.places
  scale := show 0 < ((G:ℝ)^190)⁻¹ from by have := B.positive; positivity
  aligned := B.aligned
  mass := B.mass
  b := B.b
  mixes := B.mixes
  Y₂ := B.Y₂
  A₂ := B.A₂
  base := B.base
  pure := B.pure
  z := B.z
  hz := fun j => (B.reserve_active j).mono (B.B.c j).le

local notation "u₀" => stage S Y₀ h₀ A₁ B seed U₁ hU₁
omit [IsTotallyComplex E] in
theorem common : (u₀).p.signals = S₀ := rfl

def old_layout {β : Type} {d : β → Band} {r : β → Parts X Y} {θ : ℝ}
    (l : S.Placement d r θ) : OldLayout hζ V U fee D A d r θ (u₀).p :=
  S.layout seed Y₀ h₀ A₁ U₁ hU₁ l

omit [IsTotallyComplex E] in
theorem board_active (j : Z) : (S₀).env.Typed (B.B.c j).J (boardValues B.B j) := by
  intro x y h
  funext k
  exact B.active j _ h

omit [IsTotallyComplex E] in
theorem gap_eq (n : ℕ) (v : FinPlace E) :
    (u₀).gap n v = prefixGap W v (S₀).κ (S₀).scale
      (B.base + footing (fun j => (B.reserve_active j).mono (B.B.c j).le) B.d ((G:ℝ)^250) s)
      (fun j => (B.reserve_active j).mono (B.B.c j).le) B.d ((G:ℝ)^250) s n := rfl

set_option maxHeartbeats 1500000 in
def stage_input {Q : Type} [Finite Q] (code : Z₁ → Q)
    (hc : ∀ x y : (S₀).S, (u₀).p.xmod x.1 = (u₀).p.xmod y.1 → code x.2 = code y.2 →
        ∀ j l, modO s (boardValues B.B j x l) = modO s (boardValues B.B j y l))
    (ht : ∀ v : FinPlace E, ∀ L₀ : ScaledModel v (S₀).κ,
      Read.tap (up ((G:ℝ)^250)) (fun _ => code) ≤ U₁.read L₀) :
    (u₀).Input := ⟨Q,code,hc,ht⟩

set_option maxHeartbeats 2000000 in
def stage_budget {H C : ℝ} (hH : 0 ≤ H) (lim : H ≤ (G:ℝ)^110)
    (lo : ∀ j, B.d j ≤ H) (hi : ∀ j, B.d j + R ≤ H)
    {M₁ M₂ : Type} {I₁ I₂ : Sector} {f₁ : (S₀).S → M₁} {f₂ : B.Y₂ → M₂}
    (hf₁ : (S₀).env.Typed I₁ f₁) (hf₂ : B.A₂.Typed I₂ f₂)
    (F₁ : Z → M₁ → Γ → 𝓞 E) (F₂ : Z → M₂ → Γ → 𝓞 E)
    (rows : ∀ j, boardValues B.B j = F₁ j ∘ f₁) (letters : ∀ j, B.z j = F₂ j ∘ f₂)
    (hn : 0 ≤ seed.ε + seed.price + (S.fleet.work.join Y₀).err)
    (hr : seed.ε + seed.price + (S.fleet.work.join Y₀).err +
      2*rawSize I₁ f₁ H + rawSize I₂ f₂ H ≤ S.B.scale * (C * (G:ℝ)^110)) :
    (u₀).Budget C where
  scaled := rfl
  deep := rfl
  full := S.full
  nonneg := by
    rw [← S.cost_eq seed Y₀ h₀ A₁ U₁ hU₁] at hn
    exact hn
  H := H
  height := hH
  limited := lim
  floor := lo
  roof := hi
  M₁ := M₁
  M₂ := M₂
  I₁ := I₁
  I₂ := I₂
  f₁ := f₁
  f₂ := f₂
  hf₁ := hf₁
  hf₂ := hf₂
  F₁ := F₁
  F₂ := F₂
  rows := rows
  letters := letters
  raw := by
    rw [← S.cost_eq seed Y₀ h₀ A₁ U₁ hU₁] at hr
    exact hr
end Sheet
end
end Erdos137.Price
#print axioms Erdos137.Price.Sheet.stage
#print axioms Erdos137.Price.StageRun.literal_input
#print axioms Erdos137.Price.Sheet.stage_budget


namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open NumberField Finset Filter Real OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K] (T : Finset (FinPlace K))

theorem closed_superset : ∃ S : Finset (FinPlace K), T ⊆ S ∧ Closed S ∧ support S = support T := by
  have hp : ∀ᶠ v : FinPlace K in cofinite, v.abv (support T) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one
      (Nat.cast_ne_zero.mpr (support_pos T).ne' : (support T:K) ≠ 0))
  let S := (eventually_cofinite.mp hp).toFinset
  have mem (v : FinPlace K) : v ∈ S ↔ v.resPrime.val ∣ support T := by
    simp only [S,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    rw [← map_natCast (algebraMap (𝓞 K) K),v.abv_eq_one_iff,v.natCast_mem,not_not]
  have hs : T ⊆ S := fun v h => (mem v).mpr (support_dvd v h)
  refine ⟨S,hs,fun v hv w h => (mem w).mpr (h ▸ (mem v).mp hv),?_⟩
  unfold support
  congr 1
  refine Subset.antisymm ?_ (image_mono _ hs)
  intro p h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨u,hu,hd⟩ := (v.resPrime.property.prime.dvd_finsetProd_iff (fun p => p)).mp
    ((mem v).mp hv)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
  rw [(Nat.prime_dvd_prime_iff_eq v.resPrime.property w.resPrime.property).mp hd]
  exact mem_image_of_mem _ hw

def prefixPower (b r i : ℕ) := support T ^ (b + i*r)

theorem prefix_ne (b r i : ℕ) : NeZero (prefixPower T b r i) :=
  ⟨(pow_pos (support_pos T) _).ne'⟩

theorem shift_dvd {a r l : ℕ} (ha : l ≤ a*r) (b i : ℕ) :
    prefixPower T b r i * support T ^ l ∣ prefixPower T b r (i+a) := by
  unfold prefixPower
  rw [← pow_add,add_mul,← add_assoc]
  exact pow_dvd_pow _ (Nat.add_le_add_left ha _)

theorem prefix_log (b r i : ℕ) :
    log (prefixPower T b r i) = ((b:ℝ) + i*(r:ℝ)) * log (support T) := by
  rw [prefixPower,Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_mul]

variable {T}
theorem Closed.prefix_units (hT : Closed T) (b r i : ℕ) (v : FinPlace K) (hv : v ∉ T) :
    v.abv (prefixPower T b r i) = 1 := hT.units_pow _ v hv
end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.closed_superset

namespace Erdos137.Calibration
open Finset NumberField Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price Erdos137.Scalar.Frame
open OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter ProbeCalculus.BProbe
open scoped Classical
noncomputable section
variable {K P : Type} [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {m : P → ℕ} (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
  {Y : Type} [Fintype Y] [Nonempty Y] {A : Env Y}
  {b : ℕ} (c : Fin b → Cut)
  (Φ : Fin b → ((∀ r, Fin (m r)) → 𝓞 K) →ₗ[𝓞 K] (Y → 𝓞 K))
  (ha : ∀ u i, A.Typed (c u).J (datum (Φ u) i))
  (β : Type) [Fintype β]

include ha in
theorem reserve_active (u : Fin b × Word m) :
    (family β A).Typed (wordCuts (m:=m) c u).J (reserveLetters M Φ β u) := by
  intro x y h
  funext j
  exact datum_typed (Φ u.1) (ha u.1) (fun a => ∏ i, M i (u.2 i) (a i)) (h j)

end
end Erdos137.Calibration

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open NumberField Finset Erdos137.Relative Erdos137.Up Erdos137.Price
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.PrimeSplit
open Erdos137.Taps Erdos137.Taps.Panel
open Cone ProbeCalculus WindowPrice Profile
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.Quadratic
open scoped Classical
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



open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Prior OAI.NumberTheory.Beal.Jets
variable {G s : ℕ} {W : WindowPrice.System E} {Z : Type} [Fintype Z]
  {top : Option (Whole m k) → ℝ} {R : ℝ}
variable {hζ V U fee D A o}

section
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] (x : ι → Ω → 𝓞 E)
def rowMap : (ι → 𝓞 E) →ₗ[𝓞 E] (Ω → 𝓞 E) where
  toFun a y := ∑ i, a i * x i y
  map_add' a b := by funext y; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by funext y; simp [Finset.mul_sum,mul_assoc]
omit [IsGalois ℚ E] [IsTotallyComplex E] [NumberField E] in
theorem rowMap_single (i : ι) : rowMap x (Pi.single i 1) = x i := by
  funext y
  change ∑ j, (Pi.single i 1 : ι → 𝓞 E) j * x j y = x i y
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_mul]
  · simp
omit [IsGalois ℚ E] [IsTotallyComplex E] [NumberField E] [DecidableEq ι] in
theorem rowMap_typed {B : Env Ω} {I : Sector} (hx : ∀ i, B.Typed I (x i)) (a : ι → 𝓞 E) :
    B.Typed I (rowMap x a) := by
  intro y z h
  exact sum_congr rfl fun i _ => congrArg (a i * ·) (hx i h)
end

namespace Sheet
variable (S : Sheet A G)
  (Y₀ : Stage E S.fleet.work.env) (h₀ : Y₀.Flat)
  {Z₁ : Type} [Finite Z₁] [Nonempty Z₁] (A₁ : Env Z₁)
  (c : Z → Cut) (hc : ∀ j, (c j).J = S.J)
  (b : Z → Whole m k → S.B.J × Fin (Calendar.batch G) → 𝓞 E)
  (f : Z₁ → Z × ((GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k))) ⊕
      Coordinates (2*N) (Whole m k)) → 𝓞 E) (hf : A₁.Typed S.J f)
set_option quotPrecheck false
local notation "S₀" => extraSignals S.B S.fleet Y₀ h₀ A₁

def letters (j : Z) : Γ → (S₀).S → 𝓞 E
  | .inl (.inl l) => mix S.B S.fleet (extraStage S.B S.fleet Y₀ A₁) l (b j l)
  | .inl (.inr i) => fun x => f x.2 (j,.inl (.inr i))
  | .inr i => fun x => f x.2 (j,.inr i)

local notation "cols" => letters S Y₀ h₀ A₁ b f

omit [IsTotallyComplex E] [Fintype Z] in
include hf hc in
theorem typed_letters (j : Z) (l : Γ) :
    (S₀).env.Typed (c j).J (cols j l) := by
  rw [hc]
  rcases l with (l|l)|l
  · exact mix_typed S.B S.fleet (extraStage S.B S.fleet Y₀ A₁) l (b j l)
  · intro x y h
    exact congrFun (hf h.2) (j,.inl (.inr l))
  · intro x y h
    exact congrFun (hf h.2) (j,.inr l)

variable (d : Z → ℝ) (hp : ∀ j, 0 ≤ d j) (p : Pace o top R 1)
  (hG : 0 < G) (hcap : ∀ j, d j + R ≤ (G:ℝ)^250)
  (hm : (∑ j, (c j).J.mass) = S.B.scale) (T : Finset (FinPlace E))
  {Y₂ : Type} [Finite Y₂] [Nonempty Y₂] (A₂ : Env Y₂) (base : Test E A₂) (hb : base.Pure)
  (z : Z → Y₂ → (GraphIndex (Whole m k) (Coordinates (2*N) (Whole m k)) ⊕
    Coordinates (2*N) (Whole m k)) → 𝓞 E) (hz : ∀ j, A₂.Typed (c j).J (z j))

set_option maxHeartbeats 2200000 in
def from_letters : S.SharedBoard Y₀ h₀ A₁ N o top R Z where
  B :=
    { c := c
      Φ := fun j => rowMap (cols j)
      typed := fun j _ => (rowMap_typed _ (S.typed_letters Y₀ h₀ A₁ c hc b f hf j) _).mono (c j).le
      top := fun j l => d j + top l
      pos := fun j l => add_nonneg (hp j) (le_trans (by norm_num) (p.lo l)) }
  active := fun j => rowMap_typed _ (S.typed_letters Y₀ h₀ A₁ c hc b f hf j)
  d := d
  near := fun _ _ => rfl
  pos := hp
  cap := hcap
  pace := p
  places := T
  positive := hG
  aligned := hc
  mass := hm
  b := b
  mixes := fun j l => by
    rw [← StageRun.graphBasis_eq]
    exact rowMap_single (cols j) (.inl (.inl l))
  Y₂ := Y₂
  A₂ := A₂
  base := base
  pure := hb
  z := z
  reserve_active := hz

local notation "B₀" => from_letters S Y₀ h₀ A₁ c hc b f hf d hp p hG hcap hm T A₂ base hb z hz

variable (seed : S.Seed W s)

set_option maxHeartbeats 2400000 in
def from_letters_input [NeZero s] :
    (S.stage Y₀ h₀ A₁ B₀ seed (tray hf s ((G:ℝ)^250)) (tray_taps hf s ((G:ℝ)^250)).pure).Input := by
  refine StageRun.literal_input _ (ρ:=Z × (Γ)) (a₁:=f) hf rfl (fun j l => (j,l)) ?_
  intro x j l hl
  unfold boardValues
  change rowMap (cols j) _ x = _
  suffices hs : ∀ inst : DecidableEq Γ, letI := inst
      rowMap (cols j) (Pi.single l 1) x = f x.2 (j,l) from hs _
  intro inst
  letI := inst
  rw [rowMap_single]
  rcases l with (l|l)|l
  · exact (hl l rfl).elim
  · rfl
  · rfl
end Sheet
end
end Erdos137.Price
#print axioms Erdos137.Price.Sheet.from_letters_input
