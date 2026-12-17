import PriceMean
import OAI.NumberTheory.Beal.JetBounds.Bridge

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Relative
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical Pointwise
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (v : FinPlace E)

def slotMap (g : Gal(E/ℚ)) := emb v g⁻¹

omit [IsGalois ℚ E] in
theorem slot_norm (g : Gal(E/ℚ)) (x : E) :
    ‖slotMap v g x‖ = v.abv (g x) := by rw [slotMap,emb_norm,inv_inv]

omit [IsGalois ℚ E] in
theorem slot_at (g : Gal(E/ℚ)) (x : E) :
    slotMap v g x = emb v 1 (g x) := by simp [slotMap,emb_apply]

def slotEquiv : Gal(E/ℚ) ≃ (E →+* ℂ_[v.resPrime]) :=
  Equiv.ofBijective (slotMap v) ((show Function.Bijective (emb v) from ⟨emb_inj v,emb_surj v⟩).comp
    (Equiv.inv Gal(E/ℚ)).bijective)

def exactFee (P : Prism v.resPrime E) (s k : ℕ) (g h : Gal(E/ℚ)) :=
  -log ‖P.ev (s+k,slotMap v h) (P.eta (s,slotMap v g))‖

omit [IsGalois ℚ E] in
theorem fee_nonneg (P : Prism v.resPrime E) (s k : ℕ) (g h : Gal(E/ℚ)) :
    0 ≤ exactFee v P s k g h :=
  neg_nonneg.mpr (log_nonpos (norm_nonneg _) (P.norm_ev_le_one ..))

omit [IsGalois ℚ E] in
theorem fee_test (P : Prism v.resPrime E) (s k : ℕ) (g h : Gal(E/ℚ)) (x : 𝓞 E) :
    v.abv ((h*g⁻¹) x - (x:E)^(v.resPrime.val^k)) ≤
      ‖P.ev (s+k,slotMap v h) (P.eta (s,slotMap v g))‖ := by
  let y := g⁻¹ • x
  have h1 : slotMap v g y = emb v 1 x := by
    rw [slot_at]
    change emb v 1 (g (g⁻¹ (x:E))) = _
    rw [← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply]
  have h2 : slotMap v h y = emb v 1 ((h*g⁻¹) x) := by rw [slot_at]; rfl
  have hx : ‖slotMap v g y‖ ≤ 1 := by
    simpa only [P.ev_of] using P.norm_ev_le_one (s,slotMap v g) (P.of y)
  let z := P.of y - P.teich s (slotMap v g y)
  have hz : P.ev (s,slotMap v g) z = 0 := by
    simp only [z,map_sub,P.ev_of,P.ev_teich _ _ _ hx,sub_self]
  have ht : ‖P.ev (s+k,slotMap v h) z‖ =
      v.abv ((h*g⁻¹) x - (x:E)^(v.resPrime.val^k)) := by
    rw [show z = _ from rfl,map_sub,P.ev_of,
      P.teich_consistent (P.isTeich_teich ..) s k (slotMap v g) (slotMap v h),
      P.ev_teich _ _ _ hx,h1,h2,← map_pow,← map_sub,emb_norm,inv_one,AlgEquiv.one_apply]
  obtain ⟨a,ha⟩ := (P.ker _ _).mp hz
  rw [← ht,ha,map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (P.norm_ev_le_one ..)

omit [IsGalois ℚ E] in
theorem integer_log {x : 𝓞 E} (hx : x ≠ 0) :
    -log (v.abv (x:E)) = (depth v.asIdeal x:ℝ) * log v.resPrime.val / v.e := by
  have hn : (0:ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.prop.pos
  rw [FinPlace.abv_eq_val,RingOfIntegers.coe_eq_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity hx,FinPlace.valToReal_exp,Real.log_zpow,FinPlace.step,
    Real.log_rpow hn,Int.cast_neg,Int.cast_natCast,depth]
  ring

theorem inert_card : Nat.card (inertia v.asIdeal) = v.e := by
  let _ : NeZero v.resPrime.val := ⟨v.resPrime.prop.ne_zero⟩
  let _ : v.asIdeal.LiesOver (Ideal.span {(v.resPrime.val:ℤ)}) := ⟨v.under_int.symm⟩
  exact inertia_card v.resPrime.prop v.asIdeal

omit [IsGalois ℚ E] in
theorem finiteAt : Finite (𝓞 E ⧸ v.asIdeal) := by
  apply Nat.finite_of_card_ne_zero
  change Ideal.absNorm _ ≠ 0
  rw [v.absNorm_eq]
  exact pow_ne_zero _ v.resPrime.property.ne_zero

def sigmaFee (w : 𝓞 E) (g h : Gal(E/ℚ)) :=
  if h*g⁻¹ ∈ inertia v.asIdeal then
    (depth v.asIdeal ((h*g⁻¹) • w - w):ℝ) * log v.resPrime.val / v.e else 0

theorem same_bound (P : Prism v.resPrime E) {w : 𝓞 E} (hw : depth v.asIdeal w = 1)
    (s : ℕ) (g h : Gal(E/ℚ)) : exactFee v P s 0 g h ≤ sigmaFee v w g h := by
  by_cases he : h = g
  · subst h
    have hz : P.ev (s,slotMap v g) (P.eta (s,slotMap v g)) = 0 :=
      (P.ker _ _).mpr (dvd_refl _)
    simp [exactFee,sigmaFee,hz,depth_zero]
  have ht (x : 𝓞 E) : v.abv ((h*g⁻¹) • x - x : 𝓞 E) ≤
      ‖P.ev (s+0,slotMap v h) (P.eta (s,slotMap v g))‖ := by
    simpa only [pow_zero,pow_one] using! fee_test v P s 0 g h x
  unfold sigmaFee exactFee
  split
  next hh =>
    let _ := finiteAt v
    have hn : (h*g⁻¹) • w - w ≠ 0 := by
      intro hn
      apply he
      apply mul_inv_eq_one.mp
      exact congrArg Subtype.val (uniform_injective v.asIdeal hw (a₁:=⟨_,hh⟩) (a₂:=1)
        (by simpa using sub_eq_zero.mp hn))
    rw [← integer_log v hn]
    exact neg_le_neg (log_le_log (v.abv.pos_iff.mpr (by exact_mod_cast hn)) (ht w))
  next hh =>
    rw [inertia,Ideal.mem_inertia] at hh
    obtain ⟨x,hx⟩ := not_forall.mp hh
    exact neg_nonpos.mpr (log_nonneg ((v.abv_eq_one_iff _).mpr hx ▸ (ht x)))

end
end Erdos137.Price
#print axioms Erdos137.Price.same_bound
