import ScalarFrameCarryUniform
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Uniform
variable (s : Uniform R F) {n : ℕ}

def lift (x : F) : R := (s.onto x).choose
@[simp] theorem lift_reduce (x : F) : s.reduce (s.lift x) = x := (s.onto x).choose_spec

def expand (x : Fin n → F) : R := ∑ i, s.T^i.val*s.lift (x i)

theorem split (x : Fin (n+1) → F) :
    s.expand x = s.lift (x 0) + s.T*s.expand (fun i : Fin n => x i.succ) := by
  unfold expand
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  refine congrArg (_+·) (sum_congr rfl fun i _ => ?_)
  rw [pow_succ',mul_assoc]

theorem generated (x : R) (n : ℕ) : ∃ d : Fin n → F, ∃ y : R, x = s.expand d + s.T^n*y := by
  induction n generalizing x with
  | zero => exact ⟨0,x,by simp [expand]⟩
  | succ n ih =>
    have h : s.T ∣ x - s.lift (s.reduce x) :=
      (s.zero _).mp (by rw [map_sub,lift_reduce,sub_self])
    obtain ⟨y,hy⟩ := h
    obtain ⟨d,z,hz⟩ := ih y
    refine ⟨Fin.cons (s.reduce x) d,z,?_⟩
    rw [s.split]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [hz] at hy
    rw [pow_succ]
    linear_combination hy

theorem unique [IsDomain R] {d e : Fin n → F}
    (h : s.T^n ∣ s.expand d - s.expand e) : d = e := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have he := (s.zero _).mpr (dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) h)
    have hz := (s.zero s.T).mpr (dvd_refl _)
    rw [s.split,s.split e] at he h
    simp only [map_sub,map_add,map_mul,lift_reduce,hz,zero_mul,add_zero,sub_eq_zero] at he
    rw [he,add_sub_add_left_eq_sub,← mul_sub,pow_succ'] at h
    obtain ⟨y,hy⟩ := h
    have hh : (fun i : Fin n => d i.succ) = fun i => e i.succ :=
      ih ⟨y,mul_left_cancel₀ s.ne (hy.trans (mul_assoc ..))⟩
    exact funext (Fin.cases he (fun i => congrFun hh i))

def digits [IsDomain R] (n : ℕ) : (Fin n → F) ≃ s.Trunc n :=
  Equiv.ofBijective (fun d => s.cut n (s.expand d)) ⟨
    fun _ _ h => s.unique ((s.eq n _ _).mp h),by
      intro x
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨d,z,hz⟩ := s.generated y n
      refine ⟨d,((s.eq n y _).mpr ?_).symm⟩
      exact ⟨z,by rw [hz,add_sub_cancel_left]⟩⟩

theorem card [IsDomain R] [Finite F] (n : ℕ) :
    Nat.card (s.Trunc n) = Nat.card F ^ n := by
  rw [← Nat.card_congr (s.digits n),Nat.card_fun,Nat.card_fin]

theorem finite_trunc [IsDomain R] [Finite F] (n : ℕ) : Finite (s.Trunc n) :=
  Finite.of_equiv _ (s.digits n)

end Uniform

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
