import GeomAssembly
import GeomBundle
import GeomClear

/-! Two-state deformed polynomial product formula: the Newton-cut
step in S §A5, before empirical projection. State one keeps D
formal, state two specializes it at 1. No deformed product
formula is required as input. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section

variable {A K X ν : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
  [Field K] [NumberField K] [IsTotallyComplex K] [Fintype X] [Finite ν]
  {i : K →+* A} {S : Gauss.System i}

omit [CharZero A] [Algebra.IsAlgebraic ℚ A] [IsTotallyComplex K] in
private theorem chooseR {t : ℝ} (ht : 0 < t) (C F : ℝ) (W : Finset (FinPlace K))
    (H : ∀ v : FinPlace K, S.Ω v t → ℝ) (hb : ∀ v, Mean.Bdd (H v))
    (G : InfinitePlace K → ℝ) :
    ∃ R : ℝ, (∀ v ∈ W, ∀ ω, C-t*R ≤ H v ω) ∧ ∀ w, F-R ≤ G w/t := by
  choose B hB using hb
  obtain ⟨R,hR⟩ := ((Set.finite_range (fun v : W => (C+B v)/t)).union
    (Set.finite_range (fun w => F-G w/t))).bddAbove
  refine ⟨R,fun v hv ω => ?_,fun w => ?_⟩
  · have hu : (C+B v)/t ≤ R := hR (Or.inl ⟨⟨v,hv⟩,rfl⟩)
    linarith [(div_le_iff₀' ht).mp hu,(abs_le.mp (hB v ω)).1]
  · exact sub_le_comm.mp (show F-G w/t ≤ R from hR (Or.inr ⟨w,rfl⟩))

set_option maxHeartbeats 1600000 in
theorem twoState (hS : Core S) (L : Layout Plane X)
    (T : X → MvPolynomial ν A) (hne : T ≠ 0) (hi : ∀ x, T x ∈ intPoly ν A)
    (W : Finset (FinPlace K)) {t q : ℝ} (ht : 0 < t) (hq : 0 ≤ q)
    {w : ν → ℝ} (g : InfinitePlace K → Shift i T w t q)
    (hg : ∀ j, (g j).η = j.embedding) :
    (∑ v ∈ W, v.place.weight * S.mean v t (fun ω => poly S.arena S.cold L T w -
      poly S.arena (S.lab ω) L T w)) ≤
      𝔼 σ : K →+* ℂ, (g (InfinitePlace.mk σ)).price S.arena S.cold L := by
  let C := poly S.arena S.cold L T w
  let H (v : FinPlace K) (ω : S.Ω v t) := poly S.arena (S.lab ω) L T w
  let G (j : InfinitePlace K) := (g j).price S.arena S.cold L
  have hb (v : FinPlace K) : Mean.Bdd (H v) := hS.bounded_poly (P:=T) L v t w
  let s := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := insert_nonempty ..
  have hL : L.supp ⊆ s := by simp [s]
  obtain ⟨D,F,hD,hclear⟩ := clear_coeff (fun j => (g j).P)
  apply le_of_forall_pos_le_add
  intro ζ hζ
  let δ := ζ/2/(1+q)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : (1+q)*δ = ζ/2 := mul_div_cancel₀ _ (by positivity : 1+q ≠ 0)
  obtain ⟨R,hR,hF⟩ := chooseR ht C F W H hb (fun j => G j+(1+q)*δ)
  obtain ⟨V,hV,ha⟩ := approx W R (show 0 < δ/(2*t) by positivity)
  let k := 2*t + 4*(mass W + mass V)
  have hmass (J : Finset (FinPlace K)) : 0 ≤ mass J :=
    sum_nonneg fun v _ => v.place.weight_pos.le
  have hk : 0 < k := by
    have hw0 := hmass W
    have hv0 := hmass V
    unfold k
    positivity
  let ε := min (δ/6) (ζ/2/k)
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have hsmall : 5*ε < δ := by linarith only [show ε ≤ δ/6 from min_le_left _ _,hδ]
  have hfee : k*ε ≤ ζ/2 := (le_div_iff₀' hk).mp (min_le_right _ _)
  have hev (u : ℝ) : ∀ᶠ n : ℕ in atTop, u ≤ n*ε := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (u/ε))] with n hn
    exact (div_le_iff₀ he).mp hn
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (ha.and
    ((simultaneous hS.cold_good L hne g he (show 2*ε < δ by linarith) ht hq).and
      ((hev (err s (InfinitePlace K))).and
        (hev (log (1+Fintype.card (InfinitePlace K) : ℝ)))))).exists
  obtain ⟨m,hm,hmv,hml,hz⟩ := h₁
  obtain ⟨d,hd,hc,hcut⟩ := h₂
  let Y := coeff (tpow T n) d
  choose U hJ hU hA using hcut
  let Z j := (D:A)^n • U j
  have hiZ (j) : (∀ x, IsIntegral ℤ (Z j x)) ∧
      ∀ σ : A →+* ℂ, ∑ x, ‖σ (Z j x)‖ ≤ exp (n*ε + n*F) := by
    obtain ⟨J,hlog,hj⟩ := hJ j
    unfold Z
    rw [hj]
    obtain ⟨h₁,h₂⟩ := hclear j n J
    refine ⟨h₁,fun σ => (h₂ σ).trans ?_⟩
    rw [exp_add]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    by_cases h : J.card = 0
    · rw [h,Nat.cast_zero]; positivity
    exact (log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mp hlog
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hd.pos
  have hd' : (D:A)^n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD)
  let b := ((D:K)^n)⁻¹
  have hz0 (j) : i b • Z j = U j := by
    simp only [b,map_inv₀,map_pow,map_intCast,Z,inv_smul_smul₀ hd']
  have hp (j) (h : Z j ≠ 0) : cost S S.cold (L.pow n) (Z j) ≤
      wt d w + n*(C-δ+2*ε) := by
    have hu : U j ≠ 0 := fun hu => h (by unfold Z; rw [hu,smul_zero])
    have hm' : S.arena.emb ∘ U j ≠ 0 :=
      fun h' => hu (funext fun x => (map_eq_zero _).mp (congrFun h' x))
    have heq : S.arena.emb ∘ Z j = S.arena.emb ((D:A)^n) • (S.arena.emb ∘ U j) := by
      funext x; simp [Z]
    unfold cost
    rw [heq,real_smul _ _ ((map_ne_zero _).mpr hd') hm',S.cold_emb,
      trivAV_eq_one hd',log_one,zero_add]
    exact hU j hu
  have hc₁ : wt d w+n*(C-ε) ≤ cost S S.cold (L.pow n) Y := by
    unfold cost Y C; linarith only [hc]
  have hc₂ : cost S S.cold (L.pow n) Y ≤ wt d w+n*(C+ε) := by
    unfold cost Y C; linarith only [hd.le hS.cold_good w]
  have hw (v) (_ : v ∈ W) (ω : S.Ω v t) :
      cost S (S.lab ω) (L.pow n) Y ≤ wt d w+n*(H v ω+ε) := by
    unfold cost Y H; linarith only [hd.le (hS.good ω) w]
  have hh := assemble hS (L.pow n) hs ((L.supp_pow n).trans hL) hV
    hn ht he hsmall h₃ h₄ C (wt d w) ((1+q)*δ) R F H hb hR G hF
    Y hd.ne (int_coeff_pow hi n d) hc₁ hc₂ hw Z b (fun j => (hiZ j).1)
    hp (fun j => (hiZ j).2) (fun j σ hσ => by
      rw [hz0]; exact hA j σ (hσ.trans (hg j).symm)) hm hmv hml hz
  refine hh.trans ?_
  rw [hδ',add_assoc]
  exact add_le_add le_rfl (by linarith only [show (2*t + 4*(mass W + mass V))*ε ≤ ζ/2 from hfee])

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.twoState
