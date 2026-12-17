import GeomNoise
import OAI.NumberTheory.Beal.Bose.SeedBasic

/- The duplicated 1 in each seed slot contributes the entire slot
   sum. Therefore the empirical mean for a finite alphabet belongs
   to the rationals and is independent of the extension. -/
noncomputable section
namespace Erdos137.Relative.Joint.Noise
open OAI.NumberTheory.Beal Finset
open scoped OAI.NumberTheory.Beal.Seed Classical BigOperators
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

omit [CharZero F] [IsAlgClosed F] in
private theorem slot_sum_raw (n : ℕ) (z : F) (h : 2 < n) (hz : IsPrimitiveRoot z (n-1)) :
    (∑ j : Fin n, z^(j.val-1)) = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_succ]
    have he : ∑ i ∈ Finset.range n, z^i = 0 := hz.geom_sum_eq_zero (by omega)
    rw [← Fin.sum_univ_eq_sum_range (fun i => z^i)] at he
    simpa using he

private theorem slot_sum (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    {b : ℝ} (p : Seed.Index b) :
    (∑ j : Fin (Seed.q p.val (Seed.cutoff b)), Seed.slot F j) = 1 := by
  apply slot_sum_raw _ _ _ (Seed.root_isPrimitiveRoot ..)
  have hp := p.val.property.two_le
  have hb := p.property
  refine lt_of_lt_of_le (b := (2:ℕ)^2) (by norm_num) ?_
  unfold Seed.q
  exact (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem seed_sum (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    (b : ℝ) [Fintype (Seed b)] : (∑ x : Seed b, Seed.value F x) = 1 := by
  let : Fintype (Seed.Index b) := Fintype.ofFinite _
  let K := fun p : Seed.Index b => Fin (Seed.q p.val (Seed.cutoff b))
  let f := fun p (x : K p) => Seed.slot F (p := p.val) (n := Seed.cutoff b) x
  let e : Seed b ≃ ∀ p, K p := Equiv.refl _
  calc
    _ = ∑ x : ∀ p, K p, ∏ p, f p (x p) :=
      Fintype.sum_equiv e _ _ fun x => Seed.value_eq F x
    _ = ∏ p, ∑ j, f p j := (Fintype.prod_sum f).symm
    _ = 1 := prod_eq_one fun p _ => slot_sum F p

theorem seed_mean (b : ℝ) [Fintype (Seed b)] (σ : F →+* ℂ) :
    (𝔼 x : Seed b, σ (Seed.value F x)) = (Nat.card (Seed b) : ℂ)⁻¹ := by
  rw [expect,← map_sum,seed_sum,map_one,Nat.card_eq_fintype_card]
  simp [NNRat.smul_def]

theorem seed_center (b : ℝ) [Fintype (Seed b)] (σ : F →+* ℂ) (x : Seed b) :
    center (fun y : Seed b => σ (Seed.value F y)) x =
      σ (Seed.value F x - (Nat.card (Seed b) : F)⁻¹) := by
  rw [center,seed_mean,map_sub,map_inv₀,map_natCast]

end Erdos137.Relative.Joint.Noise
#print axioms Erdos137.Relative.Joint.Noise.seed_center
