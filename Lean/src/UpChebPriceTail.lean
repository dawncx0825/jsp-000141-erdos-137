import UpChebPriceSchedule
import OAI.NumberTheory.Beal.Jets.PrismConstruction
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.JetBounds.LocalJets
import UpChebRealTiles
import PricePriorEdgeRate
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
open scoped Topology

theorem large_factor (X Z : ℕ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ j : Parts X Z, 1 ≤ portion j * k := by
  obtain ⟨u,hu⟩ := (Set.finite_range (fun j : Parts X Z => 1 / portion j)).bddAbove
  use max 0 u, le_max_left ..
  intro j
  rw [mul_comm]
  exact (div_le_iff₀ (portion_pos j)).mp ((hu (Set.mem_range_self _)).trans (le_max_right ..))

def historicError (C k : ℝ) (G : ℕ) :=
  (eps G * (G:ℝ)^80) * sensitivity hζ V fee D +
    (k*C*((G:ℝ)^110)⁻¹ + (eps G * (G:ℝ)^80)*(4*k*edgeCount hζ V U fee D A))

theorem historicError_zero (C k : ℝ) :
    Tendsto (historicError hζ V U fee D A C k) atTop (𝓝 0) := by
  have ht : Tendsto (fun G : ℕ => ((G:ℝ)^110)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by decide : (110:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa only [zero_mul,mul_zero,add_zero] using!
    ((decay 80).mul_const (sensitivity hζ V fee D)).add
      ((ht.const_mul (k*C)).add ((decay 80).mul_const (4*k*edgeCount hζ V U fee D A)))

variable [IsTotallyComplex E] {N : ℕ} {W : WindowPrice.System E} (p : Assembly W A G N)
def historicBounds (x : ↥p.old → Historic p.B) :=
  (∀ j : MarkIndex p.B.J I X Z, |p.B.old j.1 j.2.2| ≤ (G:ℝ)^80) ∧
  (∀ j, historyWidth p.old x j ≤ batch G*(G:ℝ)^80) ∧
  (∀ j, |batch G*p.B.old j.1 j.2.2 - historyWidth p.old x j| ≤
    eps G*(batch G*(G:ℝ)^80))

set_option maxHeartbeats 1500000 in
omit [IsTotallyComplex E] in
theorem historicError_bound {C k raw cap : ℝ} (hk : 0 ≤ k) (hG : 0 < G)
    (hh : p.B.H = (G:ℝ)^300)
    (x : ↥p.old → Historic p.B) (hx : historicBounds hζ V U fee D A p x)
    (h₀ : 0 ≤ p.errors + raw)
    (hr : p.ε + p.δ + (p.F.work.join p.Y).err + raw ≤ p.B.scale * (C*(G:ℝ)^110))
    (hc : cap ≤ (G:ℝ)^80) :
    deviation hζ V fee D p.old x (eps G) + k / (G:ℝ)^300 * (p.errors + raw) * cap ≤
      historicError hζ V U fee D A C k G * p.B.scale := by
  have he := edge_small p.B hζ V U fee D A p.hb
  rw [hh] at he
  have hd : p.errors + raw ≤ p.B.scale *
      (C*(G:ℝ)^110 + edgeCount hζ V U fee D A * (4*eps G*(G:ℝ)^300)) := by
    unfold Assembly.errors
    rw [mul_add]
    linarith only [hr,he]
  have hd' := deviation_control hζ V fee D p.old x (g:=(G:ℝ)^80) (by positivity)
    hx.1 hx.2.1 hx.2.2
  have hg : 0 < (G:ℝ) := by positivity
  have hk' : 0 ≤ k / (G:ℝ)^300 := by positivity
  refine (add_le_add hd' ((mul_le_mul_of_nonneg_left hc (mul_nonneg hk' h₀)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hk') (by positivity)))).trans_eq ?_
  unfold historicError
  field_simp

end
end Erdos137.Price
#print axioms Erdos137.Price.historicError_zero
#print axioms Erdos137.Price.historicError_bound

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



open Filter Real Calendar
set_option maxHeartbeats 4000000 in
omit [IsGalois F E] [Algebra F K] [IsGalois F K] [IsScalarTower F K E] in
theorem large_average (C : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ G : ℕ in atTop, ∀ T : Finset (FinPlace E), baseSupport E a ⊆ T → ∀ widths : Finset ℝ,
    ∃ y : ℝ, ∀ {α : Type} (s : Finset α) (d : α → Band), (∀ i ∈ s, y ≤ (d i).lo) →
      (∑ i ∈ s, ((d i).len + log t + 1)) ≤ (G:ℝ)^80 →
      ∃ T' : Finset (FinPlace E), Disjoint T T' ∧
    ∀ {Z : Type} [Fintype Z] {k : ℕ} {W : WindowPrice.System E} (b : Parts X Y → ℝ)
      (R : Fin (k+1) → Reading E),
    (∀ j, ∃ (N₀ : ℕ) (_ : NeZero N₀) (p : Assembly W A G N₀)
      (c : Run Z p.signals o N) (d₀ : Z → ℝ)
      (M₁ : Type) (K₁ : Sector) (f : p.signals.S → M₁) (H : ℝ)
      (F₁ : Z → M₁ → GraphIndex J (Coordinates (2*N) J) ⊕ Coordinates (2*N) J → 𝓞 E)
      (x : ↥p.old → Historic p.B),
      R j = Run.read (a:=a) (q:=q) (i:=i) hr hζ V U fee D A L c ∧
      b = p.B.pastMean ∧ p.B.H = (G:ℝ)^300 ∧
      c.aux = p.aux (basal (boardValues_typed c.B c.ht) d₀) ∧
      p.signals.env.Typed K₁ f ∧ 0 ≤ H ∧ (∀ j, c.d j ≤ H) ∧ (∀ j, d₀ j ≤ H) ∧
      (∀ j, boardValues c.B j = F₁ j ∘ f) ∧
      (∀ j : ↥p.old, (x j).matchesOld (p.tracks j)) ∧
      (∀ j, (x j).d.len ∈ widths ∧ ∃ i ∈ s, (x j).d = d i) ∧
      historicBounds hζ V U fee D A p x ∧ 0 ≤ p.errors + rawSize K₁ f H ∧
      p.ε + p.δ + (p.F.work.join p.Y).err + rawSize K₁ f H ≤ p.B.scale*(C*(G:ℝ)^110)) →
      oldRate hζ V fee D b - ξ ≤ (𝔼 j, lossOn (R j) W T') := by
  let _ := Jets.jets E
  have lower := Jets.lower E (Jets.prisms E)
  obtain ⟨k,hk,hport⟩ := large_factor X Y
  filter_upwards [eventually_gt_atTop 0,
    (historicError_zero hζ V U fee D A C k).eventually_le_const hξ] with G hG hsmall T hT widths
  have hk' : 0 ≤ k / (G:ℝ)^300 := by positivity
  obtain ⟨y,hy⟩ := large_schedule (a:=a) (q:=q) (i:=i) (o:=o)
    hr hζ V U fee D A L T hT _ hk' (eps_pos G) widths lower
  refine ⟨y,fun {α} s d hd hcap => ?_⟩
  obtain ⟨T',hdis,hpay⟩ := hy s d hd
  refine ⟨T',hdis,?_⟩
  intro Z _ n W b R hw
  refine le_expect univ_nonempty fun j _ => ?_
  obtain ⟨N₀,hN,p,c,d₀,M₁,K₁,f,H,F₁,x,hr',hb,hh,he,hf,h₀,h₁,h₂,hF₁,hm,hx,hme,hp,her⟩ := hw j
  rw [hr',hb]
  refine hpay p c d₀ he hf h₀ h₁ h₂ F₁ hF₁ x ξ hm hx ?_ (mul_nonneg hk' hp) ?_
  · intro j
    rw [hh,div_mul_cancel₀ _ (by positivity)]
    exact hport (x j).j.2.2
  exact (historicError_bound hζ V U fee D A p hk hG hh x hme hp her hcap).trans
    (mul_le_mul_of_nonneg_right hsmall p.B.scale_pos.le)
end
end Erdos137.Price
#print axioms Erdos137.Price.large_average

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

variable [IsTotallyComplex E] {N : ℕ} {W : WindowPrice.System E} (p : Assembly W A G N)

def selectedOld (x : ↥p.old → Historic p.B) (j : MarkIndex p.B.J I X Z) :=
  univ.filter fun i => (x i).j = j

variable (x : ↥p.old → Historic p.B) (d : ↥p.old → Band)

omit [IsTotallyComplex E] in
theorem padded_width (h : ∀ i, (x i).d = padded G (d i))
    (j : MarkIndex p.B.J I X Z) :
    historyWidth p.old x j =
      (∑ i ∈ selectedOld hζ V U fee D A p x j, (d i).len) +
      (selectedOld hζ V U fee D A p x j).card * (2*eps G) := by
  unfold historyWidth
  rw [← sum_filter]
  simp only [selectedOld,h,padded_len,sum_add_distrib,sum_const,nsmul_eq_mul]

set_option maxHeartbeats 900000 in
omit [IsTotallyComplex E] in
theorem measured_of_tiles
    (h : ∀ i, (x i).d = padded G (d i))
    (h₁ : ∀ j : MarkIndex p.B.J I X Z,
      (∑ i ∈ selectedOld hζ V U fee D A p x j, (d i).len) = batch G * p.B.old j.1 j.2.2)
    (h₂ : ∀ j : MarkIndex p.B.J I X Z, |p.B.old j.1 j.2.2| ≤ (G:ℝ)^80/2)
    (h₃ : ∀ j, 4*((selectedOld hζ V U fee D A p x j).card:ℝ) ≤ batch G * (G:ℝ)^80) :
    historicBounds hζ V U fee D A p x := by
  have he : eps G ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hg := eps_pos G
  refine ⟨fun j => (h₂ j).trans (half_le_self (by positivity)),fun j => ?_,fun j => ?_⟩
  · rw [padded_width hζ V U fee D A p x d h j,h₁]
    linarith only [h₃ j,
      mul_le_mul_of_nonneg_left ((abs_le.mp (h₂ j)).2) (Nat.cast_nonneg (batch G)),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (selectedOld hζ V U fee D A p x j).card)]
  rw [padded_width hζ V U fee D A p x d h j,h₁,sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (by positivity)]
  have hn : 0 ≤ ((selectedOld hζ V U fee D A p x j).card:ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left (h₃ j) hg.le,mul_nonneg hg.le hn]

theorem batch_total {ι : Type} {G : ℕ} (s : Finset ι) (u : ι → Fin (batch G))
    (w : ι → ℝ) (b : ℝ)
    (h : ∀ k, (∑ i ∈ s with u i = k, w i) = b) :
    (∑ i ∈ s, w i) = batch G*b := by
  rw [← sum_fiberwise s u]
  simp only [h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]

theorem batch_count {ι : Type} {G : ℕ} (s : Finset ι) (u : ι → Fin (batch G))
    (h : ∀ k, 4*((s.filter (fun i => u i = k)).card:ℝ) ≤ (G:ℝ)^80) :
    4*(s.card:ℝ) ≤ batch G*(G:ℝ)^80 := by
  have H := sum_le_sum (s:=univ) (fun k _ => h k)
  have h' := sum_fiberwise s u (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h'
  rwa [← mul_sum,h',sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at H

omit [IsTotallyComplex E] in
theorem measured_of_slots
    (h : ∀ i, (x i).d = padded G (d i))
    (h₁ : ∀ j : MarkIndex p.B.J I X Z, ∀ k,
      (∑ i ∈ selectedOld hζ V U fee D A p x j with (x i).k = k, (d i).len) =
        p.B.old j.1 j.2.2)
    (h₂ : ∀ j : MarkIndex p.B.J I X Z, |p.B.old j.1 j.2.2| ≤ (G:ℝ)^80/2)
    (h₃ : ∀ j k, 4*(((selectedOld hζ V U fee D A p x j).filter
      (fun i => (x i).k = k)).card:ℝ) ≤ (G:ℝ)^80) :
    historicBounds hζ V U fee D A p x :=
  measured_of_tiles hζ V U fee D A p x d h
    (fun j => batch_total _ (fun i => (x i).k) _ _ (h₁ j))
    h₂ (fun j => batch_count _ (fun i => (x i).k) (h₃ j))

theorem padded_capacity {α : Type} (s : Finset α) (d : α → Band) (G : ℕ) (t : ℝ)
    (h : (∑ i ∈ s, (d i).len) + s.card * (log t + 3) ≤ (G:ℝ)^80) :
    (∑ i ∈ s, ((padded G (d i)).len + log t + 1)) ≤ (G:ℝ)^80 := by
  have he : eps G ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  refine le_trans (b:=∑ i ∈ s, ((d i).len + (log t + 3))) (sum_le_sum fun i _ => ?_) ?_
  · rw [padded_len]
    linarith only [he]
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add] using h

theorem rawSize_nonneg {X M : Type} [Finite X] [Nonempty X] {f : X → M} {I : Sector}
    {H : ℝ} (hH : 0 ≤ H) : 0 ≤ rawSize I f H := by
  apply mul_nonneg (mul_nonneg I.mass_pos.le hH)
  exact log_nonneg (by
    exact_mod_cast (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f))

omit [IsTotallyComplex E] in
theorem historic_debt {Q₁ Q₂ Y : Type} [Finite Y] [Nonempty Y] {I₁ I₂ : Sector}
    {f₁ : p.signals.S → Q₁} {f₂ : Y → Q₂} {H C : ℝ} (hH : 0 ≤ H)
    (he : 0 ≤ p.ε + p.δ + (p.F.work.join p.Y).err)
    (hr : p.ε + p.δ + (p.F.work.join p.Y).err + 2*rawSize I₁ f₁ H + rawSize I₂ f₂ H ≤
      p.B.scale * (C * (G:ℝ)^110)) :
    0 ≤ p.errors + rawSize I₁ f₁ H ∧
      p.ε + p.δ + (p.F.work.join p.Y).err + rawSize I₁ f₁ H ≤
        p.B.scale * (C * (G:ℝ)^110) := by
  have h₁ := rawSize_nonneg (I:=I₁) (f:=f₁) hH
  have h₂ := rawSize_nonneg (I:=I₂) (f:=f₂) hH
  refine ⟨add_nonneg (add_nonneg he ?_) h₁, by linarith only [h₁,h₂,hr]⟩
  unfold edgeBill
  refine sum_nonneg fun j _ => ?_
  have hu := ((p.B.C j).I ⟨0,batch_pos G⟩).mass_pos.le
  rw [(p.B.C j).mass] at hu
  have h₀ := p.hb
  have hg := eps_pos G
  positivity


end
end Erdos137.Price
#print axioms Erdos137.Price.measured_of_slots
#print axioms Erdos137.Price.padded_capacity
#print axioms Erdos137.Price.historic_debt
