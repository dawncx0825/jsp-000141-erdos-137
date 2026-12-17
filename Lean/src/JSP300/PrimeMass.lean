import JSP300.StabilityLocal
import JSP300.Inactive

namespace Erdos364.Stability
open NumberField Real Finset
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {p n : ℕ} {v : FinitePlace K}

def above (K : Type*) [Field K] [NumberField K] (p : ℕ) : Finset (FinitePlace K) :=
  if hp : p = 0 then ∅ else places (p:K) (by exact_mod_cast hp)

def ell (v : FinitePlace K) (p : ℕ) : ℝ := -log (v p)/degree K

theorem at_prime (hp : p.Prime) (hv : v ∈ above K p) : v p < 1 := by
  rw [above,dite_eq_right hp.ne_zero] at hv
  exact lt_of_le_of_ne (finite_nat v p) (mem_places.mp hv)

theorem ell_pos (hp : p.Prime) (hv : v ∈ above K p) : 0 < ell v p := by
  have h0 := FinitePlace.pos_iff (w := v) |>.mpr
    (show (p:K) ≠ 0 by exact_mod_cast hp.ne_zero)
  exact div_pos (neg_pos.mpr (log_neg h0 (at_prime hp hv))) deg_pos

theorem sum_ell (K : Type*) [Field K] [NumberField K] (hp : p.Prime) :
    ∑ v ∈ above K p, ell v p = log p := by
  unfold ell
  rw [above,dite_eq_right hp.ne_zero,← sum_div,product_log _ _ (by exact subset_rfl),arch_nat,
    mul_div_cancel_left₀ _ deg_pos.ne']

theorem local_nat (hp : p.Prime) (hv : v ∈ above K p) (hn : n ≠ 0) :
    v n = (v p)^(n.factorization p) := by
  let : NormedField K := v.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have h0 : ‖(p:K)‖ < 1 := at_prime hp hv
  have h1 := Directions.coprime_unit (Nat.coprime_ordCompl hp hn).symm h0
  have h2 := Nat.ordProj_mul_ordCompl_eq_self n p
  calc
    v n = v ((p:K)^(n.factorization p) * ↑(n / p^(n.factorization p))) := by
      rw [← Nat.cast_pow,← Nat.cast_mul]
      exact congrArg (fun m : ℕ => v (m:K)) h2.symm
    _ = _ := by rw [map_mul,map_pow,show v (↑(n / p^(n.factorization p)):K) = 1 from h1,mul_one]

theorem local_six (hp : p.Prime) (hv : v ∈ above K p) :
    v 6 = if p = 2 ∨ p = 3 then v p else 1 := by
  let : NormedField K := v.val.toNormedField
  let : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (FinitePlace.add_le v)
  have h0 : ‖(p:K)‖ < 1 := at_prime hp hv
  have hu {k : ℕ} (hk : k.Prime) (he : k ≠ p) : v k = 1 :=
    Directions.coprime_unit ((Nat.coprime_primes hk hp).mpr he) h0
  rw [show (6:K) = 2*3 by norm_num, map_mul]
  by_cases h2 : p = 2
  · subst p
    have h : v 3 = 1 := by simpa using hu Nat.prime_three (by decide)
    simp [h]
  have he : v 2 = 1 := by simpa using hu Nat.prime_two (Ne.symm h2)
  by_cases h3 : p = 3
  · subst p; simp [he]
  have he' : v 3 = 1 := by simpa using hu Nat.prime_three (Ne.symm h3)
  simp [he,he',h2,h3]

theorem mass_eq (hp : p.Prime) (hv : v ∈ above K p) (hn : n ≠ 0) :
    mass n v = cp p (n.factorization p)*ell v p := by
  unfold mass cp ell
  rw [local_six hp hv,local_nat hp hv hn,log_pow]
  split
  · ring
  · rw [log_one]; ring

end
end Erdos364.Stability
