import UpTapCooling
namespace Erdos137.Taps
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Real NumberField Filter Finset Cone ProbeCalculus WindowPrice Profile
open scoped Classical
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [Fintype I]
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {W : World L.series} {c : Cut} {D : Band} {t : ℝ}

open Erdos137.Relative.Joint
variable {X : Type} {A : Env X} {ι : Type} [Fintype ι]

open Erdos137.Relative
open NeutralSubstitution (cooling denominators prime_log_pos)
attribute [local instance] Reading.finite Reading.nonempty
variable [IsGalois ℚ K] [Profiles] [JetAPI K] (P : WindowPrice.System K)
    {f : ℕ → ℝ → ℝ} {R : Reading K} (M : Markers f R)
    (ok : Rows K R.env → Prop)

def Offers (η : ℝ) : Prop :=
  ∃ (U : Test K R.env) (I : Band) (δ C z D : ℝ) (good : FinPlace K → Prop)
      (q : Nat.Primes → Test K R.env → Prop),
    R.neutral = M.G.test + U ∧ R.neutral.Pure ∧ Cheap P q U ∧
    0 < δ ∧ 0 < C ∧ (∀ᶠ v in cofinite, good v) ∧
    ∀ H : ℝ, ∃ p : Nat.Primes, H ≤ log p.val ∧
      ∀ B : ℝ, ∃ Y : Rows K R.env,
      let T := M.G.test + Y.test R.κ_pos
      ok Y ∧ q p (Y.test R.κ_pos) ∧ Y.Short D ∧
      (∀ i, (Y.D i).lo / (Y.D i).hi = z) ∧
      (∀ i, B ≤ (Y.D i).lo) ∧ (Y.count:ℝ) ≤ C * log p.val ∧
      P.C.cost (T.discount R.κ) ≤ R.disc P + η ∧
      (∀ v ∈ R.S, (P.W v R.κ).cost T ≤ R.warm P v) ∧
      (∀ v ∉ R.S, ∀ r : ℝ, r ∈ Set.Icc (0:ℝ) 1 →
        (∀ i, v.resPrime ∈ denominators I (Y.D i) → good v ∧ r = cooling I δ v.resPrime) →
        ∀ L : ScaledModel v R.κ, [L.WindowLaws] →
          (T.scale r).read L ≤ (R.neutral.scale r).read L)

theorem prepared (h : ∀ η : ℝ, 0 < η → Offers P M ok η) :
    Prepared P M ok := by
  intro η hη
  obtain ⟨U,I,δ,C,z,D,good,q,hu,hp,hcheap,hδ,hC,hg,hpick⟩ := h η hη
  obtain ⟨c,hc,B,hB⟩ := NeutralSubstitution.cooling_plan PrimeEstimate.result I hδ hg
  refine ⟨C*c,z,D,(mul_pos hC hc).le,fun ε he => ?_⟩
  obtain ⟨H,hH⟩ := hcheap.gap M.G.test he
  obtain ⟨p,hp',hy⟩ := hpick (max H 1)
  have hL := (max_le_iff.mp hp').2
  let m := C*log p.val
  let B' := max (max B 1) (m * Rows.rate z D / ε)
  have h1 : 0 < B' := zero_lt_one.trans_le ((le_max_right ..).trans (le_max_left ..))
  obtain ⟨Y,hok,hq,hshort,hz,hlo,hcount,hdisc,hwarm,hcool⟩ := hy B'
  obtain ⟨plan⟩ := hB _ Y.D fun i =>
    (le_max_left ..).trans ((le_max_left ..).trans (hlo i))
  refine ⟨Y,log p.val,B',plan.scale,hok,hshort,hz,h1,hlo,?_,hL,?_,?_,hwarm,
    fun v => (plan.range v).1,?_,?_⟩
  · refine (div_le_iff₀ h1).mpr ?_
    have hm : m * Rows.rate z D / ε ≤ B' := le_max_right ..
    rw [div_le_iff₀' he] at hm
    exact (mul_le_mul_of_nonneg_right hcount (abs_nonneg _)).trans hm
  · unfold Reading.cold
    rw [hu]
    exact hH p (max_le_iff.mp hp').1 _ hq
  · rw [← append_discount M.G M.pure]
    exact hdisc
  · intro V
    refine (plan.cost V).trans ?_
    rw [mul_right_comm C c]
    exact mul_le_mul_of_nonneg_right hcount hc.le
  · intro v hv
    exact cool_bound P R.κ_pos _ _ hp (plan.range v)
      (hcool v hv _ (plan.range v) (plan.hits v))

end
end Erdos137.Taps
#print axioms Erdos137.Taps.prepared
