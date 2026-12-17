import UpChebRealPrincipal
import UpChebRealBalanced

namespace Erdos137.PrimeSplit
open NumberField Filter Finset OAI.NumberTheory.Transcendence Arith Arith.Local Real
open PeriodRelations.Frobenius OAI.NumberTheory.Beal
open scoped Classical Topology
noncomputable section

theorem many_split (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in atTop, ∃ S : Finset Nat.Primes,
      c * exp u ≤ S.card * (u+1) ∧
      ∀ p ∈ S, exp u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp u * 2 ∧
        ∃ w : FinPlace L, w.resPrime = p ∧ w.f = 1 := by
  let a := 1 / (Fintype.card Gal(L/ℚ) : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have h := block_limit zero_lt_one (show (1:ℝ) ≤ 2 by norm_num) (distribution L 1)
  refine ⟨a/2, half_pos ha,?_⟩
  have hh : a/2 < 1 / (Fintype.card Gal(L/ℚ) : ℝ) * (2-1) := by
    change a/2 < a * (2-1); linarith
  filter_upwards [tendsto_exp_atTop.eventually (h.eventually (lt_mem_nhds hh))] with u hu
  let m := share (1 : Gal(L/ℚ))
  let T := block 1 2 (exp u)
  let S := T.filter fun p => m p ≠ 0
  have hm : ∀ p ∈ T, exp u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp u * 2 := by
    intro p hp
    simpa using (mem_block p (exp_pos u).le zero_le_one (by norm_num : (0:ℝ) ≤ 2)).mp hp
  refine ⟨S,?_,?_⟩
  · change a/2 < (∑ p ∈ T, m p * log p.val) / exp u at hu
    refine ((lt_div_iff₀ (exp_pos u)).mp hu).le.trans ?_
    have he : ∑ p ∈ S, m p * log p.val = ∑ p ∈ T, m p * log p.val :=
      sum_subset (filter_subset _ _) (fun p hp hnp => by
        have h0 : m p = 0 := not_not.mp (fun hn => hnp (mem_filter.mpr ⟨hp,hn⟩))
        rw [h0,zero_mul])
    rw [← he,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have h' := (hm p (mem_filter.mp hp).1).2
    have hp' : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
    refine (mul_le_of_le_one_left (log_pos hp').le (share_bound _ _).2).trans ?_
    rw [log_le_iff_le_exp (zero_lt_one.trans hp'),exp_add]
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos u).le)
  · intro p hp
    obtain ⟨ht,hn⟩ := mem_filter.mp hp
    refine ⟨(hm p ht).1,(hm p ht).2,?_⟩
    by_contra hnone
    apply hn
    refine sum_eq_zero fun w hw => ?_
    have hne : frob w ≠ 1 := fun hf =>
      hnone ⟨w,Subtype.ext (mem_pPlaces.mp hw),f_one hf⟩
    simp [hne]

def Eligible (K : Type) [Field K] [NumberField K] (C : ℝ) (p : Nat.Primes) : Prop :=
  ∃ (v : FinPlace K) (b : 𝓞 K), v.resPrime = p ∧ v.abv (discr K) = 1 ∧
    v.e = 1 ∧ v.f = 1 ∧ Ideal.span {b} = v.asIdeal ∧
    ∀ σ : K →+* ℂ, ‖σ b‖ ≤ exp (log p.val / Module.finrank ℚ K + C)

theorem many_eligible (K : Type) [Field K] [NumberField K] :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∃ S : Finset Nat.Primes,
      c * exp u ≤ S.card * (u+1) ∧
      ∀ p ∈ S, exp u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp u * 2 ∧ Eligible K C p := by
  let i : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let A := i.fieldRange
  let f : K ≃ₐ[ℚ] A := i.equivFieldRange
  let : FiniteDimensional ℚ A := FiniteDimensional.of_injective f.symm.toLinearMap f.symm.injective
  let : NumberField A := ⟨⟩
  obtain ⟨L,hL,hG,h,good⟩ := principal_cover A
  obtain ⟨c,hc,hS⟩ := many_split L
  obtain ⟨C,hC,hb⟩ := balanced K
  refine ⟨c,C,hc,hC,?_⟩
  have hh : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one
      (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp hh).image (fun v => v.resPrime.val)).bddAbove
  filter_upwards [hS,tendsto_exp_atTop.eventually (eventually_ge_atTop (M:ℝ))] with u hu hm
  obtain ⟨S,hc',hs⟩ := hu
  refine ⟨S,hc',?_⟩
  intro p hp
  obtain ⟨hl,hr,w,rfl,hf⟩ := hs p hp
  refine ⟨hl,hr,?_⟩
  obtain ⟨g,q,ι,rfl,hg⟩ := frobs_nonempty w
  have hf' : (finPlace A ι).f = 1 :=
    (mul_eq_one.mp ((FinPlace.f_eq (comap_finPlace ι h)).symm.trans hf)).1
  have heq : resCard A ι = resCard L ι := by
    rw [resCard_eq_pow,resCard_eq_pow,resDeg_eq_f,resDeg_eq_f,hf,hf']
  have hp' : (finPlace A ι).asIdeal.IsPrincipal := by
    apply good q.val ι g
    obtain ⟨τ,⟨hτ,hg⟩,ht⟩ := hg
    exact ⟨τ,⟨localGal_antitone ι h hτ,by rwa [heq]⟩,ht⟩
  let v := (finPlace A ι).comap f.toRingEquiv.toRingHom
  have hv : v.resPrime = (finPlace L ι).resPrime :=
    (FinPlace.resPrime_comap _ _).trans
      (Subtype.ext ((resPrime_finPlace A ι).trans (resPrime_finPlace L ι).symm))
  have hne : M < v.resPrime.val := by rw [hv]; exact_mod_cast hm.trans_lt hl
  have hd : v.abv (discr K) = 1 := of_not_not fun he => hne.not_ge (hM ⟨v,he,rfl⟩)
  have hf'' : v.f = 1 :=
    (mul_eq_one.mp ((FinPlace.f_eq (i:=f.toRingEquiv.toRingHom)
      (w:=finPlace A ι) rfl).symm.trans hf')).1
  obtain ⟨a,ha⟩ := principal_pullback f.toRingEquiv hp'
  obtain ⟨b,hb',hb''⟩ := hb v a hf'' ha
  exact ⟨v,b,hv,hd,e_one hd,hf'',hb',by rwa [← hv]⟩

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.many_eligible
