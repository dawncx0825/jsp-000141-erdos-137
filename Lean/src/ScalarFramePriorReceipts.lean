import ScalarFramePriorModulus
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

variable {ι : Type} [Fintype ι] {ix : ι → Type} [∀ j, Fintype (ix j)]
namespace Alphabet
variable (s : ∀ j, Step v (ix j)) (S : ι → Sector)

theorem full_turn (D : Band) (h : log v.resPrime.val ≤ D.len)
    (r : ℝ) (hr : 0 < r) : ∃ m : ℤ, (v.resPrime.val : ℝ)^m * r ∈ D := by
  have hp : 1 < (v.resPrime.val : ℝ) := by exact_mod_cast v.resPrime.property.one_lt
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico (Real.log_pos hp) (log r) (log D.lo)).exists
  have hv := zero_lt_one.trans hp
  have hz := mul_pos (zpow_pos hv m) hr
  refine ⟨m,?_⟩
  rw [Band.mem_iff,← log_le_log_iff D.pos hz,← log_lt_log_iff hz D.hi_pos,
    log_mul (zpow_pos hv m).ne' hr.ne',log_zpow]
  rw [D.len_eq] at h
  rw [Set.mem_Ico,zsmul_eq_mul] at hm
  constructor <;> linarith

def single (he : v.e = 1) (hf : v.f = 1) (D : (j : ι) → ix j → Band)
    (hl : ∀ j i, log v.resPrime.val ≤ (D j i).len)
    (hu : ∀ j i, t * (D j i).hi ≤ κ * log v.resPrime.val) : Tiles s κ t where
  e := he
  f := hf
  n := fun _ _ => 1
  B := fun j i _ => D j i
  cover := fun j i r hr => ⟨0,full_turn _ (hl j i) r hr⟩
  low := fun j i _ => hu j i

variable (C : Tiles s κ t)

def receipt := ∑ j, ∑ i, ∑ b, (S j).mass * t * (C.B j i b).len

theorem receipt_bound (ht : 0 ≤ t) (gap : (j : ι) → ix j → ℝ)
    (hl : ∀ j i, ∑ b, (C.B j i b).len ≤ log v.resPrime.val + gap j i) :
    receipt s S C ≤ (∑ j, (S j).mass*t*(Fintype.card (ix j) * log v.resPrime.val)) +
      ∑ j, ∑ i, (S j).mass*t*gap j i := by
  unfold receipt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : (Fintype.card (ix j):ℝ) * log v.resPrime.val =
      ∑ _i : ix j, log v.resPrime.val := by simp
  rw [he,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,← mul_add]
  exact mul_le_mul_of_nonneg_left (hl j i) (mul_nonneg (S j).mass_pos.le ht)
end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior
