import UpTapCheap
import NeutralGap
import GeomTariffSupply
import OAI.NumberTheory.Beal.NeutralSubstitution.Cooling
import OAI.NumberTheory.Beal.PrimeEstimate.Main
/- Numerical interface for S §8.3. We use all auxiliary rows in the
   cooling bill, counting even repetitions. The bounded multiplicity
   is fixed before the period prime is chosen. -/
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

theorem cool_bound [Finite X] [Nonempty X] (hk : 0 < κ) (U T : Test K A)
    (hp : T.Pure) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ L : ScaledModel v κ, [L.WindowLaws] →
      (U.scale r).read L ≤ (T.scale r).read L) :
    (P.W v κ).cost U ≤ r * P.C.cost T + (1-r)*P.C.cost U := by
  apply (P.recession_scale v hk hr.2 _).trans
  rw [← P.C_scale_nonneg hr.1]
  refine add_le_add ?_ le_rfl
  have h' : (T.scale r).Pure := by
    rw [Test.Pure, Test.all_scale]
    exact hp
  apply le_trans _ (P.dom v hk h')
  exact (P.W_transfer v hk).cost_le fun L => h L

variable [Finite X] [Nonempty X] {P} {ok : Nat.Primes → Test K A → Prop}
open Erdos364.Relative
theorem Cheap.gap {U : Test K A} (h : Cheap P ok U) (T : Test K A)
    {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, ∀ p : Nat.Primes, R ≤ log p.val → ∀ V, ok p V →
      (P.C.cost (T+U) - P.C.cost (T+V))*log p.val ≤ ε := by
  obtain ⟨R,hR⟩ := h _ he
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp (Neutral.discr_unit (K:=K))).image
    (fun v => log v.resPrime.val)).bddAbove
  refine ⟨max R (b+1), fun p hp V hv => (le_div_iff₀ (prime_log_pos p)).mp ?_⟩
  obtain ⟨_|v, hvp⟩ := Place.base_surjective (K:=K) (some p)
  · contradiction
  obtain rfl : v.resPrime = p := Option.some.inj hvp
  have hu : v.abv (discr K) = 1 := by
    by_contra hn
    exact (lt_add_one b).not_ge (((max_le_iff.mp hp).2).trans (hb ⟨v, hn, rfl⟩))
  rw [sub_le_iff_le_add']
  apply le_trans _ (hR v hu (max_le_iff.mp hp).1 V hv T)
  exact P.C_transfer.cost_mono (by gcongr; exact le_self_add)

end
end Erdos137.Taps
#print axioms Erdos137.Taps.cool_bound
#print axioms Erdos137.Taps.Cheap.gap
