import PriceRestrict

namespace Erdos137.Price
open Real Finset NumberField Erdos137.Shift Pair Erdos137.Scalar.Sink.Cyclotomic
open scoped Classical
noncomputable section
variable {E K : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  [Field K] [NumberField K] [Algebra K E] [IsGalois ℚ K] {M p : ℕ} [NeZero M]
  {ζ : E} (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (P : Ideal (𝓞 E)) [P.IsPrime] [Finite (𝓞 E ⧸ P)] [P.LiesOver (Ideal.span {(p:ℤ)})]
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M) (hp : p.Prime)

omit [IsGalois ℚ E] [P.IsPrime] [Finite (𝓞 E ⧸ P)] [P.LiesOver (Ideal.span {(p:ℤ)})] in
theorem inertia_const (c : ℝ) :
    (∑ _ : inertia P, c)/(Nat.card (inertia P):ℝ) = c := by
  have h : (Fintype.card (inertia P):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Nat.card_eq_fintype_card,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ h]

include hm hg hu hp in
theorem link_right {k : ℕ} (hk : 0 < k) (g : Gal(E/ℚ)) (f : ℕ → ℝ) :
    (∑ σ : inertia P, f (expo hζ ((frob P)^k * σ.val * g))) / (Nat.card (inertia P):ℝ)
      = ∑ j ∈ tags M, link M (p^k) (expo hζ g) j * f j := by
  by_cases he : p = M
  · subst p
    rw [inertia_sum hζ hm P hg hu,inertia_card_M hζ hm P hg hu,Nat.cast_sub hm.one_lt.le,Nat.cast_one]
    simp only [link,hm.ne_one,ite_false,dvd_pow_self M hk.ne',ite_true,← mul_sum]
    ring
  · have hd : ¬ M ∣ p^k := fun h => he ((Nat.prime_dvd_prime_iff_eq hm hp).mp
      (hm.dvd_of_dvd_pow h)).symm
    have hj : (p^k*expo hζ g)%M ∈ tags M := by
      rw [← frob_label hζ hm P hp he k 1 g]
      exact (tag hζ hm _).property
    simp only [frob_label hζ hm P hp he,inertia_const,link,hm.ne_one,hd,ite_false,
      ite_mul,one_mul,zero_mul,sum_ite_eq,hj,ite_true]

include hm hg hu hp in
theorem link_left {k : ℕ} (hk : 0 < k) (g : Gal(E/ℚ)) (f : ℕ → ℝ) :
    (∑ σ : inertia P, f (expo hζ (((frob P)^k * σ.val)⁻¹ * g))) / (Nat.card (inertia P):ℝ)
      = ∑ i ∈ tags M, link M (p^k) i (expo hζ g) * f i := by
  by_cases he : p = M
  · subst p
    have eq : (∑ σ : inertia P, f (expo hζ (((frob P)^k * σ.val)⁻¹ * g)))
        = ∑ i ∈ tags M, f i := by
      rw [← inertia_sum hζ hm P hg hu 1 (((frob P)^k)⁻¹*g) f]
      simpa only [one_mul,mul_inv_rev,mul_assoc,Equiv.inv_apply,Subgroup.coe_inv] using
        Equiv.sum_comp (Equiv.inv (inertia P)) (fun σ => f (expo hζ (σ.val * (((frob P)^k)⁻¹*g))))
    rw [eq,inertia_card_M hζ hm P hg hu,Nat.cast_sub hm.one_lt.le,Nat.cast_one]
    simp only [link,hm.ne_one,ite_false,dvd_pow_self M hk.ne',ite_true,← mul_sum]
    ring
  · have hd : ¬ M ∣ p^k := fun h => he ((Nat.prime_dvd_prime_iff_eq hm hp).mp
      (hm.dvd_of_dvd_pow h)).symm
    suffices hs : ∀ σ : inertia P, f (expo hζ (((frob P)^k * σ.val)⁻¹ * g)) =
        ∑ i ∈ tags M, link M (p^k) i (expo hζ g) * f i by
      simp only [hs,inertia_const]
    intro σ
    let t := ((frob P)^k * σ.val)⁻¹ * g
    have ht : (p^k*expo hζ t)%M = expo hζ g := by
      rw [← frob_label hζ hm P hp he k σ t,show (frob P)^k * σ.val * t = g from mul_inv_cancel_left _ _]
    rw [sum_eq_single_of_mem (expo hζ t) (tag hζ hm t).property]
    · change f (expo hζ t) = _
      simp [link,hm.ne_one,hd,ht]
    · intro i hi hi'
      have hh : (p^k*i)%M ≠ expo hζ g := by
        intro hh
        have hc := Nat.ModEq.cancel_left_of_coprime (hm.coprime_iff_not_dvd.mpr hd).gcd_eq_one
          (show p^k*i ≡ p^k*expo hζ t [MOD M] from hh.trans ht.symm)
        exact hi' (hc.eq_of_lt_of_lt (tag_bounds hm ⟨i,hi⟩).2 (bounds hζ hm.one_lt t).2)
      simp [link,hm.ne_one,hd,hh]

def oriented (k : ℕ) (f : Gal(E/ℚ) → Gal(E/ℚ) → ℝ) :=
  ∑ g, (∑ σ : inertia P, f g ((frob P)^k * σ.val * g)) / (Nat.card (inertia P):ℝ)

include hm hg hu hp in
theorem oriented_right {k : ℕ} (hk : 0 < k) (f : Gal(E/ℚ) → ℕ → ℝ) :
    oriented P k (fun g t => f g (expo hζ t)) =
      ∑ g, ∑ j ∈ tags M, link M (p^k) (expo hζ g) j * f g j :=
  sum_congr rfl fun g _ => link_right hζ hm P hg hu hp hk g (f g)

include hm hg hu hp in
theorem oriented_left {k : ℕ} (hk : 0 < k) (f : ℕ → Gal(E/ℚ) → ℝ) :
    oriented P k (fun g t => f (expo hζ g) t) =
      ∑ g, ∑ i ∈ tags M, link M (p^k) i (expo hζ g) * f i g := by
  trans ∑ g, (∑ σ : inertia P, f (expo hζ (((frob P)^k * σ.val)⁻¹ * g)) g) / (Nat.card (inertia P):ℝ)
  · rw [oriented,← sum_div,← sum_div,sum_comm]
    conv_rhs => rw [sum_comm]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    let b := (frob P)^k * σ.val
    simpa only [Equiv.coe_mulLeft,inv_mul_cancel_left] using
      Equiv.sum_comp (Equiv.mulLeft b) (fun g => f (expo hζ (b⁻¹*g)) g)
  · exact sum_congr rfl fun g _ => link_left hζ hm P hg hu hp hk g (fun i => f i g)

end
end Erdos137.Price
#print axioms Erdos137.Price.oriented_left
#print axioms Erdos137.Price.oriented_right
