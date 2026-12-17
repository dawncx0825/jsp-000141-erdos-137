/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/NeutralSubstitution/LocalBoxes.lean,
Apache License 2.0. Adapted to quadratic flags and relative denominator primes.
-/
import NeutralDenominators
import NeutralFrob
import OAI.NumberTheory.Beal.NeutralSubstitution.LocalBoxes

noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative.Neutral
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Gauge OAI.NumberTheory.Beal
open NeutralSubstitution (finitePart finitePart_mean primePart primePart_mean finite_primes
  denominators_eventually prime_log_pos prime_pos logBand logBand_lo logBand_hi Box Row)
open scoped Classical

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]

/-- Flag coefficient budgets (in log units). -/
def flagRate (F : Flag R) (D : Band) (i : Fin 2) : ℝ :=
  if i = 0 then D.lo * (F.w / 2) else -D.hi * (F.w / 2)

section
variable (φ : Gal(K/ℚ))

def image (F : Flag R) (i j : Fin 2) : K := φ (F.coeff K i j)

def cross (F : Flag R) (x : Row K) := image φ F 0 0 * x 1 - image φ F 0 1 * x 0

def flagBox (F : Flag R) (D : Band) : Box K :=
  ⟨fun i j => image φ F i j, flagRate F D⟩

lemma flagBox_det (F : Flag R) (D : Band) :
    (flagBox φ F D).det = 1 := by
  let a := φ.toRingEquiv.toRingHom.comp (algebraMap R K)
  let b := a.comp (algebraMap (𝓞 R) R)
  have hd := congrArg b F.det
  rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,map_one] at hd
  exact hd

lemma flagBox_unit (F : Flag R) (D : Band) (v : FinPlace K) :
    (flagBox φ F D).UnitDet v := by simp [Box.UnitDet, flagBox_det]

lemma flagBox_vol (F : Flag R) (D : Band) :
    (flagBox φ F D).vol = (D.lo - D.hi) * (F.w / 2) := by
  simp [Box.vol, flagBox, Fin.sum_univ_two, flagRate, sub_eq_add_neg, add_mul]

lemma flagBox_mono {F : Flag R} {D D' : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox φ F D).Contains v x) (h : D' ≤ D) :
    (flagBox φ F D').Contains v x := by
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c, fun i => (hc i).trans <| exp_le_exp.mpr ?_, hx⟩
  have hw := div_nonneg F.w_nonneg zero_le_two
  obtain ⟨hl, hu⟩ := Band.le_iff.mp h
  simp only [flagBox, flagRate]
  split <;> gcongr

lemma flagBox_bound {F : Flag R} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox φ F D).Contains v x) (i) :
    v.abv (x i) ≤ exp (D.lo * (F.w / 2)) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb (j) : v.abv (c j * image φ F j i) ≤ exp (D.lo * (F.w / 2)) := by
    rw [map_mul]
    have hm : v.abv (image φ F j i) ≤ 1 := v.abv_le_one
      (RingOfIntegers.mapRingHom φ.toRingEquiv.toRingHom (F.coeff K j i))
    refine (mul_le_of_le_one_right (v.abv.nonneg _) hm).trans <| (hc j).trans ?_
    apply exp_le_exp.mpr
    simp only [flagBox, flagRate]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le) (div_nonneg F.w_nonneg zero_le_two)
  rw [Fin.sum_univ_two, Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans (max_le (hb 0) (hb 1))

lemma flagBox_cross {F : Flag R} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox φ F D).Contains v x) :
    v.abv (cross φ F x) ≤ exp (-D.hi * (F.w / 2)) := by
  obtain ⟨c, hc, hx⟩ := hx
  have : cross φ F x = c 1 := by
    have hd := flagBox_det φ F D
    simp [hx, cross, flagBox, Fin.sum_univ_two, Box.det] at hd ⊢
    linear_combination c 1 * hd
  rw [this]
  exact hc 1

end
variable (s : Input R K) (φ : Gal(K/ℚ))

/-- Local permitted row at a denominator place. -/
def Loose (v : FinPlace K) (x : Row K) : Prop :=
  ∃ (a : K) (b : Row K), v.abv a ≤ exp (2 * log v.resPrime.val) ∧
    (∀ i, v.abv (b i) ≤ 1) ∧ ∀ i, x i = a * frob v (s.x i) + b i

lemma loose_of_integral {v : FinPlace K} {x : Row K} (h : ∀ i, v.abv (x i) ≤ 1) :
    Loose s v x :=
  ⟨0, x, by simpa using (exp_pos _).le, h, by simp⟩

lemma Loose.bound {v : FinPlace K} {x : Row K} {s : Input R K}
    (hx : Loose s v x) (i) :
    v.abv (x i) ≤ exp (2 * log v.resPrime.val) := by
  obtain ⟨a, b, ha, hb, hx⟩ := hx
  rw [hx i]
  refine (v.isNonarchimedean _ _).trans (max_le ?_ ((hb i).trans ?_))
  · rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (RingOfIntegers.mapRingHom
      (frob v).toRingEquiv.toRingHom (s.x i)))).trans ha
  · exact one_le_exp_iff.mpr (mul_nonneg zero_le_two (prime_log_pos _).le)

lemma eventually_loose_box :
    ∀ᶠ v in cofinite, ∃ B : Box K, B.UnitDet v ∧ B.Exact v ∧
      B.vol = 2 * log v.resPrime.val ∧ (∀ x, B.Contains v x → Loose s v x) := by
  obtain ⟨i, hi⟩ : ∃ i, (s.x i : K) ≠ 0 := by
    by_contra! h
    exact s.x_ne_zero (funext fun i => Subtype.ext (h i))
  have hu : ∀ᶠ v : FinPlace K in cofinite, ∀ τ : Gal(K/ℚ), v.abv (τ (s.x i)) = 1 :=
    eventually_all.mpr fun τ => Place.eventually_iff_fin.mp
      (Place.eventually_one ((map_ne_zero_iff τ τ.injective).mpr hi))
  filter_upwards [hu] with v hv
  let B : Box K :=
    { b := ![fun j => frob v (s.x j), Pi.single (1-i) 1]
      w := ![2 * log v.resPrime.val, 0] }
  refine ⟨B, ?_, ?_, by simp [B, Box.vol, Fin.sum_univ_two], ?_⟩
  · fin_cases i <;> simpa [Box.UnitDet, Box.det, B] using hv (frob v)
  · intro j
    fin_cases j
    · refine ⟨((v.resPrime.val : K)⁻¹)^2, ?_⟩
      simp [v.abv_resPrime, B, two_mul, exp_add, sq, exp_log (prime_pos _)]
    · exact ⟨1, by simp [B]⟩
  · rintro x ⟨c, hc, rfl⟩
    refine ⟨c 0, c 1 • B.b 1, hc 0, ?_, fun j => by rw [Fin.sum_univ_two]; rfl⟩
    intro j
    by_cases hj : j = 1 - i
    · simpa [B, hj] using hc 1
    · simp [B, hj]

variable (S : Finset (FinPlace K)) (D : Band)

/-- The local requirements on an auxiliary row at a finite place. -/
structure Local (v : FinPlace K) (x : Row K) : Prop where
  flag : v ∈ S → (flagBox φ (s.flag v) D).Contains v x
  integral : v ∉ S → v.resPrime ∉ dens (s.classFor φ) s.window D → ∀ i, v.abv (x i) ≤ 1
  loose : v ∉ S → Loose s v x

/-- The requirements, with discount `d` at infinity. -/
structure Admits (d : ℝ) (D : Band) (x : Row K) : Prop where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K) i, v (x i) ≤ exp (-D.hi * d)
  fin : ∀ v, Local s φ S D v x

variable {s φ S D} in
lemma Admits.restrict {d : ℝ} {D' : Band} {x : Row K} (h : Admits s φ S d D x)
    (hd : 0 ≤ d) (hD : D' ≤ D) : Admits s φ S d D' x where
  ne := h.ne
  small v i := (h.small v i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp hD).2) hd))
  fin v := {
    flag hv := flagBox_mono φ ((h.fin v).flag hv) hD
    integral hv hp := (h.fin v).integral hv (fun he => hp (dens_anti _ _ hD he))
    loose := (h.fin v).loose }

def denRate : Place K → ℝ :=
  primePart (dens (s.classFor φ) s.window D) (fun p => 2 * log p.val)

lemma denRate_mean : HasMean (denRate s φ D) (2 * denLog (s.classFor φ) s.window D) := by
  rw [denLog, Finset.mul_sum]
  exact primePart_mean K _ _

lemma denRate_nonneg (v : FinPlace K) : 0 ≤ denRate s φ D (.fin v) := by
  rw [denRate, primePart]
  split
  · exact mul_nonneg zero_le_two (prime_log_pos _).le
  · exact le_rfl

variable {s φ S D} in
lemma Local.bound {v : FinPlace K} {x : Row K} (h : Local s φ S D v x) (hv : v ∉ S) (i) :
    v.abv (x i) ≤ exp (denRate s φ D (.fin v)) := by
  rw [denRate, primePart]
  split
  · exact (h.loose hv).bound _
  · rw [exp_zero]
    exact h.integral hv ‹_› _

def flagTotal : ℝ := ∑ v ∈ S, v.place.weight * ((s.flag v).w / 2)

def flagPart : Place K → ℝ := finitePart S (fun v => (s.flag v).w / 2)

lemma flagPart_mean : HasMean (flagPart s S) (flagTotal s S) := finitePart_mean S _

lemma one_box_bound :
    ∃ C B : ℝ, ∀ (D : Band), B ≤ D.lo → ∀ (d : ℝ),
      C - (2 * denLog (s.classFor φ) s.window D + (D.lo - D.hi) * flagTotal s S) / 2 ≤ -D.hi * d →
      ∃ x, Admits s φ S d D x := by
  obtain ⟨C, hC⟩ := Box.minkowski _ S.finite_toSet
  have hns := S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨B, hB⟩ := denominators_eventually s.window (hns.and (eventually_loose_box s))
  refine ⟨C, B, ?_⟩
  intro D hD d hd
  have h (v : FinPlace K) :
      ∃ F : Box K, F.UnitDet v ∧ (v ∉ S → F.Exact v) ∧
        denRate s φ D (.fin v) + (D.lo - D.hi) * flagPart s S (.fin v) ≤ F.vol ∧
        (v ∉ S → v.resPrime ∉ dens (s.classFor φ) s.window D → F = Box.std) ∧
        (∀ x, F.Contains v x → Local s φ S D v x) := by
    simp only [denRate, primePart, flagPart, finitePart]
    by_cases hp : v.resPrime ∈ dens (s.classFor φ) s.window D
    · obtain ⟨hn, F, hu, he, hv, hl⟩ := hB D hD v (Finset.mem_filter.mp hp).1
      change v ∉ S at hn
      refine ⟨F, hu, fun _ => he, by simp [hp, hn, hv], by simp [hp], fun x hx => ?_⟩
      exact ⟨fun h => (hn h).elim, fun _ h => (h hp).elim, fun _ => hl _ hx⟩
    by_cases hv : v ∈ S
    · refine ⟨flagBox φ (s.flag v) D, flagBox_unit φ _ _ _, by simp [hv],
        by simp [hv, hp, flagBox_vol], by simp [hv], fun x hx => ?_⟩
      exact ⟨fun _ => hx, fun h => (h hv).elim, fun h => (h hv).elim⟩
    · refine ⟨Box.std, by simp, by simp, by simp [hv, hp], by simp, fun x hx => ?_⟩
      have hi := Box.integral_std _ hx
      exact ⟨fun h => (hv h).elim, fun _ _ => hi, fun _ => loose_of_integral _ hi⟩
  choose F hu he hv hs hl using h
  obtain ⟨x, hx, hf, hi⟩ := hC F
    ((hns.and ((finite_primes _).eventually_cofinite_notMem)).mono
      (fun v h => hs v h.1 h.2))
    hu he ((denRate_mean s φ D).add ((flagPart_mean s S).const_mul (D.lo - D.hi))) hv
    (by simp [denRate, primePart, flagPart, finitePart])
  exact ⟨x, hx, fun v i => (hi v i).trans (exp_le_exp.mpr hd), fun v => hl v _ (hf v)⟩

open scoped Topology

/-- For any discount strictly below half the width, we get an auxiliary row on
every sufficiently narrow and high band. -/
lemma admits_one (hpnt : PrimeResult (s.classFor φ)) {d : ℝ} (hd : d < (s.window.width / 2)) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ hg : 0 < g,
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hg t) x := by
  obtain ⟨C, B, h⟩ := one_box_bound s φ S
  have hnear : ∀ᶠ g in 𝓝 (0 : ℝ),
      0 - (2 * ((1 / s.window.lo - exp g / s.window.hi)/2) +
        (1 - exp g) * flagTotal s S) / 2 < -exp g * d := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp [Band.width] at hd ⊢
    linarith
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (hnear.and (gt_mem_nhds s.window.len_pos))]
    with g hg'
  intro hg
  have hlim := (tendsto_const_nhds (x := C) |>.div_atTop tendsto_exp_atTop).sub
    ((((denLog_limit hpnt s.window hg hg'.2).const_mul 2).add_const
      ((1 - exp g) * flagTotal s S)).div_const 2)
  filter_upwards [hlim.eventually_le_const hg'.1,
    tendsto_exp_atTop.eventually (eventually_ge_atTop B)] with t ht hB
  refine h _ hB _ ?_
  rw [logBand_lo, logBand_hi]
  field_simp at ht ⊢
  linarith

end Erdos364.Relative.Neutral
