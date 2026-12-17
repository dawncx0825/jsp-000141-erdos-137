import ScalarFrameCarryMultiply
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Polynomial
variable {K : Type} [Field K] {n : ℕ} [NeZero n]
  (s : Uniform R F) (r : 𝓞 K →+* R) (δ : 𝓞 K)

def unitIndex (n : ℕ) [NeZero n] (k : ℕ) := (⟨k%n,Nat.mod_lt k (NeZero.pos n)⟩ : Fin n)
def power (n : ℕ) [NeZero n] (k : ℕ) (u : 𝓞 K) :=
  pick (unitIndex n k) (δ^(k/n)*u)

theorem power_eval (ht : s.T^n = r δ) (k : ℕ) (u : 𝓞 K) :
    evaluate r s.T n (power δ n k u) = s.T^k * r u := by
  change (∑ i : Fin n, s.T^i.val*r (power δ n k u i)) = _
  rw [Fintype.sum_eq_single (unitIndex n k)]
  · simp only [power,pick,Pi.single_eq_same,map_mul,map_pow,← ht,← pow_mul,← mul_assoc,
      ← pow_add]
    rw [show (unitIndex n k).val = k%n from rfl,Nat.mod_add_div]
  intro i hi
  simp [power,pick,hi]

theorem approximate (ht : s.T^n = r δ) (hr : Function.Surjective (s.reduce.comp r))
    (N : ℕ) (z : R) : ∃ x : Vec K n, s.T^N ∣ z - evaluate r s.T n x := by
  induction N with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨x,w,hw⟩ := ih
    obtain ⟨a,ha⟩ := hr (s.reduce w)
    have hw' : s.T ∣ w-r a :=
      (s.zero _).mp (by rw [map_sub,sub_eq_zero];exact ha.symm)
    refine ⟨x+power δ n k a,?_⟩
    rw [map_add,power_eval s r δ ht,← sub_sub,hw,← mul_sub,pow_succ]
    exact mul_dvd_mul_left _ hw'

def truncated (n N : ℕ) : Vec K n →+ s.Trunc N :=
  (s.cut N).toAddMonoidHom.comp (evaluate r s.T n)

theorem onto (ht : s.T^n = r δ) (hr : Function.Surjective (s.reduce.comp r))
    (N : ℕ) : Function.Surjective (truncated s r n N) := by
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z,hz⟩ := approximate s r δ ht hr N y
  exact ⟨z,((s.eq _ _ _).mpr hz).symm⟩

theorem compatible (ht : s.T^n = r δ) (N : ℕ) (x y : Vec K n) :
    truncated s r n N ((residue n δ).prod x y) =
      truncated s r n N x * truncated s r n N y := by
  change s.cut N (evaluate r s.T n _) = s.cut N (evaluate r s.T n x) * s.cut N (evaluate r s.T n y)
  rw [multiply r s.T δ ht,map_mul]

end Polynomial

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
