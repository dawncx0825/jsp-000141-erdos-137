import ScalarFrameEndLeaves
import ScalarFrameEndPeriod

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet Profile
open scoped Classical BigOperators
noncomputable section
variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

open Real (log)
variable [Fintype ι] (u : Tape K ι S t) (a : Pass K ι p t)
    (ds : List (Pass K ι p t))

set_option maxHeartbeats 700000 in
theorem digit_entropy (j : ι) :
    log (Set.range ((append u a).f j)).ncard ≤
      log (Set.range (u.f j)).ncard +
      Fintype.card (a.ix j) * log a.v.resPrime.val := by
  let f := u.f j
  let g := (append u a).f j
  let r := fun x : Set.range f × (a.s j).Digit =>
    ((a.s j).put x.1 x.2 : 𝓞 K)
  have hs : Set.range g ⊆ Set.range r := by
    rintro _ ⟨w,rfl⟩
    exact ⟨(⟨_,⟨w.1,rfl⟩⟩,w.2 j),rfl⟩
  have h := Set.ncard_le_ncard hs (Set.finite_range r)
  have hc : (Set.range g).ncard ≤ Nat.card (Set.range f × (a.s j).Digit) :=
    h.trans (Nat.card_le_card_of_surjective (Set.rangeFactorization r)
      Set.rangeFactorization_surjective)
  rw [Nat.card_prod,Nat.card_coe_set_eq,(a.s j).digit_card a.tiles.f] at hc
  have h₀ : 0 < (Set.range g).ncard :=
    (Set.ncard_pos (Set.finite_range g)).mpr (Set.range_nonempty g)
  have h₁ : 0 < (Set.range f).ncard :=
    (Set.ncard_pos (Set.finite_range f)).mpr (Set.range_nonempty f)
  have hp : 0 < (a.v.resPrime.val:ℝ) := Nat.cast_pos.mpr a.v.resPrime.property.pos
  have hb := Real.log_le_log (show 0 < ((Set.range g).ncard:ℝ) from Nat.cast_pos.mpr h₀) (Nat.cast_le.mpr hc)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (Nat.cast_pos.mpr h₁).ne' (by positivity),
    Real.log_pow] at hb
  exact hb

theorem net_append :
    (append u a).entropy - (append u a).length ≤ u.entropy - u.length := by
  let r := fun (I : Sector) (D : Band) => I.mass * D.len
  change (append u a).entropy - accumulated (append u a) r ≤ _
  rw [accumulated_append,sub_add_eq_sub_sub,sub_right_comm]
  refine sub_le_sub ?_ (le_refl u.length)
  rw [Tape.entropy,Tape.entropy,additional,← Finset.sum_sub_distrib]
  refine sum_le_sum fun j _ => sub_le_iff_le_add.mpr ?_
  have hp : 1 < (a.v.resPrime.val : ℝ) := by exact_mod_cast a.v.resPrime.property.one_lt
  have hc : Fintype.card (a.ix j) * log a.v.resPrime.val ≤
      ∑ i, ∑ k, (a.tiles.B j i k).len := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun i _ => covered_period hp (a.tiles.B j i) (a.tiles.cover j i))
  have hh := mul_le_mul_of_nonneg_left ((digit_entropy u a j).trans
    (add_le_add le_rfl hc)) (S j).mass_pos.le
  simpa only [mul_add,Finset.mul_sum,r] using hh

theorem net_play :
    (play u ds).entropy - (play u ds).length ≤ u.entropy - u.length := by
  induction ds generalizing u with
  | nil => exact le_rfl
  | cons a ds ih => exact (ih (append u a)).trans (net_append u a)

theorem depth_play (ht : h ≤ t) (hu : ∀ i, h ≤ u.top i) :
    ∀ i, h ≤ (play u ds).top i := by
  induction ds generalizing u with
  | nil => exact hu
  | cons a ds ih =>
    refine ih (append u a) ?_
    rintro (i|i)
    · exact hu i
    exact ht

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms digit_entropy
#print axioms net_play
#print axioms depth_play
