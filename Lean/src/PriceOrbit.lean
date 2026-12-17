import PriceSlots

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical Pointwise
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (v : FinPlace E)

def arith : Gal(E/ℚ) :=
  let _ := finiteAt v
  frob v.asIdeal

theorem arith_stab (k : ℕ) : arith v ^ k ∈ MulAction.stabilizer Gal(E/ℚ) v.asIdeal := by
  let _ := finiteAt v
  exact Subgroup.pow_mem _ (frob_spec v.asIdeal).mem_stabilizer k

theorem arith_power (k : ℕ) (x : 𝓞 E) :
    (arith v ^ k) • x - x ^ (v.resPrime.val ^ k) ∈ v.asIdeal := by
  let _ := finiteAt v
  let _ : v.asIdeal.LiesOver (Ideal.span {(v.resPrime.val:ℤ)}) := ⟨v.under_int.symm⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_smul,pow_succ,pow_mul,← Ideal.Quotient.eq,map_pow]
    have ht := Ideal.Quotient.eq.mpr ((frob_spec v.asIdeal) ((arith v ^ k) • x))
    rw [residue_size v.asIdeal v.resPrime.val,map_pow,Ideal.Quotient.eq.mpr ih] at ht
    exact ht

def inOrbit (k : ℕ) (g h : Gal(E/ℚ)) : Prop :=
  (arith v ^ k)⁻¹ * (h * g⁻¹) ∈ inertia v.asIdeal

theorem orbit_iff (k : ℕ) (g h : Gal(E/ℚ)) :
    inOrbit v k g h ↔ ∀ x : 𝓞 E, (h*g⁻¹) • x - x^(v.resPrime.val^k) ∈ v.asIdeal := by
  rw [inOrbit,inertia,Ideal.mem_inertia]
  refine forall_congr' fun x => ?_
  have hs : (arith v ^ k) • v.asIdeal = v.asIdeal := arith_stab v k
  rw [← Ideal.smul_mem_pointwise_smul_iff (a:=arith v ^ k),smul_sub,
    mul_smul,smul_inv_smul,hs]
  rw [← Ideal.Quotient.eq,← Ideal.Quotient.eq,Ideal.Quotient.eq.mpr (arith_power v k x)]

theorem orbit_param (k : ℕ) (g h : Gal(E/ℚ)) (he : inOrbit v k g h)
    {w : 𝓞 E} (hw : depth v.asIdeal w = 1) : depth v.asIdeal ((h*g⁻¹) • w) = 1 := by
  have hs : (h*g⁻¹) • v.asIdeal = v.asIdeal := by
    have hh := (MulAction.stabilizer Gal(E/ℚ) v.asIdeal).mul_mem
      (arith_stab v k) (v.asIdeal.inertia_le_stabilizer he)
    rw [mul_inv_cancel_left] at hh
    exact hh
  rw [← hw]
  apply congrArg ENat.toNat
  rw [emultiplicity_eq_emultiplicity_iff]
  intro n
  rw [Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
  simpa only [smul_pow',hs] using (Ideal.smul_mem_pointwise_smul_iff
    (a:=h*g⁻¹) (S:=v.asIdeal^n) (x:=w))

def shiftFee (k : ℕ) (g h : Gal(E/ℚ)) :=
  if inOrbit v k g h then log v.resPrime.val / v.e else 0

theorem shift_bound (P : Prism v.resPrime E) {w : 𝓞 E} (hw : depth v.asIdeal w = 1)
    (s k : ℕ) (hk : 0 < k) (g h : Gal(E/ℚ)) : exactFee v P s k g h ≤ shiftFee v k g h := by
  have ht (x : 𝓞 E) : v.abv ((h*g⁻¹) • x - x^(v.resPrime.val^k) : 𝓞 E) ≤
      ‖P.ev (s+k,slotMap v h) (P.eta (s,slotMap v g))‖ := by
    change v.abv (algebraMap (𝓞 E) E ((h*g⁻¹) • x - x^(v.resPrime.val^k))) ≤ _
    rw [map_sub,map_pow]
    exact fee_test v P s k g h x
  unfold exactFee shiftFee
  split
  next he =>
    have h1 := orbit_param v k g h he hw
    have h0 : w ≠ 0 := fun hz => by rw [hz,depth_zero] at hw; contradiction
    have h2 : (h*g⁻¹) • w ≠ 0 := fun hz => by rw [hz,depth_zero] at h1; contradiction
    have hn (x : 𝓞 E) (hx : x ≠ 0) (hd : depth v.asIdeal x = 1) :
        v.abv (x:E) = v.step ^ (-(1:ℤ)) := by
      unfold depth at hd
      rw [FinPlace.abv_eq_step_zpow_iff,RingOfIntegers.coe_eq_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        v.intValuation_eq_exp_neg_multiplicity hx,hd,Int.ofNat_one]
    have hlt : v.abv (w:E) < 1 := by
      rw [hn w h0 hw,zpow_neg,zpow_one]
      exact inv_lt_one_of_one_lt₀ v.one_lt_step
    have hpos := v.abv.pos_iff.mpr (show (w:E) ≠ 0 by exact_mod_cast h0)
    have hlt' : v.abv ((w:E)^(v.resPrime.val^k)) < v.abv (((h*g⁻¹) • w : 𝓞 E):E) := by
      rw [hn _ h2 h1,← hn w h0 hw,map_pow]
      simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hpos hlt
        (one_lt_pow₀ v.resPrime.prop.one_lt hk.ne')
    have hh := ht w
    change v.abv (algebraMap (𝓞 E) E ((h*g⁻¹) • w - w^(v.resPrime.val^k))) ≤ _ at hh
    rw [map_sub,map_pow] at hh
    have hs : v.abv ((((h*g⁻¹) • w : 𝓞 E):E) - (w:E)^(v.resPrime.val^k)) =
        v.abv (((h*g⁻¹) • w : 𝓞 E):E) := by
      have hm (x : E) : v.abv x = ‖emb v 1 x‖ := by simp [emb_norm]
      rw [hm,hm,map_sub,sub_eq_add_neg]
      rw [hm,hm] at hlt'
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact hlt'.ne'),
        norm_neg,max_eq_left hlt'.le]
    change v.abv ((((h*g⁻¹) • w : 𝓞 E):E) - (w:E)^(v.resPrime.val^k)) ≤ _ at hh
    rw [hs] at hh
    have hl := neg_le_neg (log_le_log (lt_of_le_of_lt (v.abv.nonneg _) hlt') hh)
    rwa [integer_log v h2,h1,Nat.cast_one,one_mul] at hl
  next he =>
    rw [orbit_iff] at he
    obtain ⟨x,hx⟩ := not_forall.mp he
    exact neg_nonpos.mpr (log_nonneg ((v.abv_eq_one_iff _).mpr hx ▸ (ht x)))

end
end Erdos137.Price
#print axioms Erdos137.Price.shift_bound
