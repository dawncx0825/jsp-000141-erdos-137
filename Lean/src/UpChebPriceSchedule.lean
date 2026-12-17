import UpChebPriceWidth
import UpChebPriceLength
import UpChebPriceUnion
import UpTapCooling
import UpChebPriceAtlas
import UpChebFull
import OAI.NumberTheory.Beal.PrimeEstimate.Main
import UpChebPriceLarge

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
variable {B} {ι : Type} (o : Finset ι) (x : ↥o → Historic B)

def deviation (ε : ℝ) :=
  ∑ j : MarkIndex B.J I X Z,
    let L := (batch G:ℝ) * B.old j.1 j.2.2
    let r := historyRate B hζ V fee D j 0
    let M := historyWidth o x j
    eps G * B.ω₀ * |L*r| + B.ω j * |(L-M)*r| + B.ω j * M * (ε / Up.factor j)

set_option maxHeartbeats 800000 in
theorem old_deviation (ε : ℝ) :
    oldRate hζ V fee D B.pastMean * B.scale - oldYield hζ V fee D o x ε ≤
      deviation hζ V fee D o x ε := by
  rw [old_total,old_grouped,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  let L := (batch G:ℝ) * B.old j.1 j.2.2
  let r := historyRate B hζ V fee D j 0
  let M := historyWidth o x j
  have he : historyRate B hζ V fee D j ε = r - ε / Up.factor j := by
    simp [r,historyRate,sub_div]
  have h₁ := mul_le_mul_of_nonneg_right (B.dev j) (abs_nonneg (L*r))
  rw [← abs_mul] at h₁
  have hp := ((B.C j).I ⟨0,batch_pos G⟩).mass_pos.le
  rw [(B.C j).mass] at hp
  have h₂ := mul_le_mul_of_nonneg_left (le_abs_self ((L-M)*r)) hp
  change B.ω₀ * L * r - B.ω j * M * historyRate B hζ V fee D j ε ≤
    eps G * B.ω₀ * |L*r| + B.ω j * |(L-M)*r| + B.ω j * M * (ε / Up.factor j)
  rw [he]
  linarith only [(abs_le.mp h₁).1,h₂]

end
end Erdos137.Price
#print axioms Erdos137.Price.old_deviation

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
def sensitivity :=
  ∑ i, ∑ l, (3 * |((packet hζ 1 t ((D i).V l)).R /
    Fintype.card Gal(E/ℚ)) / portion l| + 2 / portion l)

theorem single_deviation {ε w u b g l m c r : ℝ}
    (he : 0 ≤ ε) (hw : 0 ≤ w) (hu : 0 ≤ u) (hu' : u ≤ 2*w)
    (hb : 0 ≤ b) (hg : 0 ≤ g) (hc : 0 < c) (hl : |l| ≤ b*g)
    (hd : |l-m| ≤ ε*(b*g)) (hm : m ≤ b*g) :
    ε*w*|l*r| + u*|(l-m)*r| + u*m*(ε/c) ≤
      (w*b)*(ε*g)*(3*|r|+2/c) := by
  rw [abs_mul,abs_mul]
  have hr := abs_nonneg r
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hr) (mul_nonneg he hw)
  have h₂ := mul_le_mul hu' (mul_le_mul_of_nonneg_right hd hr)
    (mul_nonneg (abs_nonneg _) hr) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hm hu).trans
    (mul_le_mul_of_nonneg_right hu' (mul_nonneg hb hg))) (div_nonneg he hc.le)
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans_eq ?_
  ring

variable {B} {ι : Type} (o : Finset ι) (x : ↥o → Historic B)

set_option maxHeartbeats 900000 in
theorem deviation_control {g : ℝ} (hg : 0 ≤ g)
    (hl : ∀ j : MarkIndex B.J I X Z, |B.old j.1 j.2.2| ≤ g)
    (hm : ∀ j, historyWidth o x j ≤ batch G*g)
    (hd : ∀ j, |batch G*B.old j.1 j.2.2 - historyWidth o x j| ≤ eps G*(batch G*g)) :
    deviation hζ V fee D o x (eps G) ≤ B.scale * (eps G*g) * sensitivity hζ V fee D := by
  let r j := historyRate B hζ V fee D j 0
  have he : B.scale * (eps G*g) * sensitivity hζ V fee D =
      ∑ j : MarkIndex B.J I X Z, (B.ω₀*batch G)*(eps G*g)*(3*|r j|+2/Up.factor j) := by
    rw [Signals.scale,Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
      r,historyRate,sub_zero,cells,Up.factor,sensitivity]
    ring
  rw [he]
  refine sum_le_sum fun j _ => ?_
  have hu := ((B.C j).I ⟨0,batch_pos G⟩).mass_pos.le
  rw [(B.C j).mass] at hu
  have hw := (abs_le.mp (B.dev j)).2
  have he' : eps G ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hw' : B.ω j ≤ 2*B.ω₀ := by
    linarith only [hw,mul_le_mul_of_nonneg_right he' B.pos.le]
  refine single_deviation (eps_pos G).le B.pos.le hu hw' (Nat.cast_nonneg _) hg
    (factor_pos j) ?_ (hd j) (hm j)
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hl j) (Nat.cast_nonneg _)

end
end Erdos137.Price
#print axioms Erdos137.Price.deviation_control

namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

open Erdos364.Relative

omit [IsGalois ℚ E] in
theorem high_places (T : Finset (FinPlace E)) (k : ℝ) :
    ∀ᶠ v : FinPlace E in cofinite, v ∉ T ∧ v.abv (discr E) = 1 ∧
      k * (log v.resPrime.val / v.resPrime.val) ≤ 1 := by
  have ht : Tendsto (fun v : FinPlace E => v.resPrime.val) cofinite cofinite :=
    fun _ hu => Set.Finite.preimage' hu fun p _ => FinPlace.finite_resPrime E p
  rw [Nat.cofinite_eq_atTop] at ht
  have hv := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul k).comp
    (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [T.finite_toSet.eventually_cofinite_notMem, Neutral.discr_unit (K:=E),
    hv.eventually_le_const (by simp : k * 0 < 1)] with v h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem old_start (h : Distribution E) (hk : ∀ g, knots 1 b (V g) ⊆ m.s)
    (hb : ∀ g u, 0 < u → (V g).eval u = 0 ∨ (V g).eval u = 1)
    {ε : ℝ} (he : 0 < ε) (W : Finset ℝ) :
    ∃ B : ℝ, ∀ D : Band, D.len ∈ W → B ≤ D.lo →
      returns m V σ ((packet hζ 1 b V).R / Fintype.card Gal(E/ℚ) - ε) D := by
  let ω := {w : ↥W // 0 < w.val}
  have hh : ∀ᶠ t : ℝ in atTop, ∀ w : ω,
      returns m V σ ((packet hζ 1 b V).R / Fintype.card Gal(E/ℚ) - ε)
        (logBand w.property t) :=
    eventually_all.mpr fun w => old_length m V σ hζ h hk hb he w.property
  obtain ⟨a,ha⟩ := eventually_atTop.mp hh
  refine ⟨exp a,fun D hd ht => ?_⟩
  have h' := ha _ ((le_log_iff_exp_le D.pos).mpr ht) ⟨⟨D.len,hd⟩,D.len_pos⟩
  have hD : logBand D.len_pos (log D.lo) = D := by
    apply Band.ext
    · rw [logBand_lo,exp_log D.pos]
    rw [logBand_hi,exp_log D.pos,D.exp_len,div_mul_cancel₀ _ D.pos.ne']
  exact hD ▸ (show returns m V σ
    ((packet hζ 1 b V).R / Fintype.card Gal(E/ℚ) - ε) (logBand D.len_pos (log D.lo)) from h')

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.old_start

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
open NeutralSubstitution

theorem old_plan (T : Finset (FinPlace E)) (k : ℝ)
    {ε : ℝ} (he : 0 < ε) (W : Finset ℝ) :
    ∃ y : ℝ, ∀ {α : Type} (s : Finset α) (d : α → Band), (∀ i ∈ s, y ≤ (d i).lo) →
      ∃ P : Finset (FinPlace E),
      (∀ v ∈ P, v ∉ T ∧ v.abv (discr E) = 1 ∧ k*(log v.resPrime.val / v.resPrime.val) ≤ 1) ∧
      Up.weighted P (fun v => log v.resPrime.val / v.resPrime.val) ≤
        ∑ i ∈ s, ((d i).len + log t + 1) ∧
      ∀ D' : Band, D'.len ∈ W → (∃ i ∈ s, D' = d i) →
        covered P t D' ∧ ∀ (j : I) (l : Parts X Z) (σ : Gal(E/ℚ)),
         returns A.m ((D j).V l) σ
           ((packet hζ 1 t ((D j).V l)).R / Fintype.card Gal(E/ℚ) - ε) D' := by
  have ht := (A.m.lt 1 A.m.start).trans_le (A.m.top 1 A.m.start)
  obtain ⟨b,hb⟩ := old_family PrimeEstimate.result ht (high_places T k)
  let ι := I × Parts X Z × Gal(E/ℚ)
  choose b' hb' using fun x : ι => old_start A.m ((D x.1).V x.2.1) x.2.2 hζ
    (distribution E) (A.bits x.1 x.2.1) ((D x.1).bit x.2.1) he W
  obtain ⟨c,hc⟩ := (Set.finite_range b').bddAbove
  refine ⟨max b c,fun {α} s d hd => ?_⟩
  obtain ⟨P,hP,hm,hv⟩ := hb s d (fun i hi => (le_max_left ..).trans (hd i hi))
  refine ⟨P,hP,hv,?_⟩
  rintro _ hw ⟨i,hi,rfl⟩
  exact ⟨hm i hi,fun j l σ => hb' (j,l,σ) _ hw
    ((hc (Set.mem_range_self _)).trans ((le_max_right ..).trans (hd i hi)))⟩

end
end Erdos137.Price
#print axioms Erdos137.Price.old_plan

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



open Real
set_option maxHeartbeats 4000000 in
omit [IsGalois F E] [Algebra F K] [IsGalois F K] [IsScalarTower F K E] in
theorem large_schedule (T : Finset (FinPlace E)) (hT : baseSupport E a ⊆ T)
    (k : ℝ) (hk : 0 ≤ k) {ε : ℝ} (hε : 0 < ε) (widths : Finset ℝ)
    (lower : Jets.Lower E) :
    ∃ y : ℝ, ∀ {α : Type} (s : Finset α) (d : α → Band), (∀ i ∈ s, y ≤ (d i).lo) →
      ∃ T' : Finset (FinPlace E), Disjoint T T' ∧
    ∀ {Z : Type} [Fintype Z] {G N₀ : ℕ} [NeZero N₀] {W : WindowPrice.System E} (p : Assembly W A G N₀)
      (c : Run Z p.signals o N) (d₀ : Z → ℝ),
    c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀) →
    ∀ {M₁ : Type} {K₁ : Sector} {f : p.signals.S → M₁} {H : ℝ},
    p.signals.env.Typed K₁ f → 0 ≤ H → (∀ j, c.d j ≤ H) → (∀ j, d₀ j ≤ H) →
    ∀ F₁ : Z → M₁ → GraphIndex J (Coordinates (2*N) J) ⊕ Coordinates (2*N) J → 𝓞 E,
    (∀ j, boardValues c.B j = F₁ j ∘ f) →
    ∀ (x : ↥p.old → Historic p.B) (ξ : ℝ),
    (∀ j : ↥p.old, (x j).matchesOld (p.tracks j)) →
    (∀ j, (x j).d.len ∈ widths ∧ ∃ i ∈ s, (x j).d = d i) →
    (∀ j, 1 ≤ Up.factor (x j).j * (k*p.B.H)) →
    0 ≤ k*(p.errors + rawSize K₁ f H) →
    deviation hζ V fee D p.old x ε + k*(p.errors + rawSize K₁ f H) *
      (∑ i ∈ s, ((d i).len + log t + 1)) ≤ ξ * p.B.scale →
    oldRate hζ V fee D p.B.pastMean - ξ ≤
      lossOn (Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L c) W T' := by
  obtain ⟨y,hy⟩ := old_plan hζ V U fee D A T k hε widths
  refine ⟨y,fun {α} s d hd => ?_⟩
  obtain ⟨T',ht',hc,hret⟩ := hy s d hd
  refine ⟨T',disjoint_left.mpr fun _ hv hv' => (ht' _ hv').1 hv,?_⟩
  intro Z _ G N₀ _ W p c d₀ he M₁ K₁ f H hf hh hd' hd₀ F₁ hF₁ x ξ hm hx ha hp herr
  have hj j := hret (x j).d (hx j).1 (hx j).2
  refine Assembly.large_sum (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L p c d₀ he lower
    hf hh hd' hd₀ F₁ hF₁ x hm T' k _ ε ξ hk hp ha (fun j => (hj j).1)
    (fun j => (hj j).2 (x j).j.2.1 (x j).j.2.2 (x j).σ)
    (fun v hv => ⟨fun h => (ht' v hv).1 (hT h),(ht' v hv).2⟩) hc ?_
  linarith only [herr,old_deviation hζ V fee D p.old x ε]

end
end Erdos137.Price
#print axioms Erdos137.Price.large_schedule
