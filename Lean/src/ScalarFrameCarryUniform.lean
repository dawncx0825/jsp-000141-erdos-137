import ScalarFrameCarryGraded
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]



structure Uniform (R F : Type) [CommRing R] [Field F] where
  T : R
  ne : T ≠ 0
  reduce : R →+* F
  onto : Function.Surjective reduce
  zero : ∀ x, reduce x = 0 ↔ T ∣ x

namespace Uniform
variable (s : Uniform R F) {n j : ℕ}

abbrev Trunc (n : ℕ) := R ⧸ Ideal.span {s.T^n}
def cut (n : ℕ) : R →+* s.Trunc n := Ideal.Quotient.mk _
theorem eq (n : ℕ) (x y : R) : s.cut n x = s.cut n y ↔ s.T^n ∣ x-y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem vanish (n : ℕ) (x : R) : s.cut n x = 0 ↔ s.T^n ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def base (hn : 0 < n) : s.Trunc n →+* F :=
  Ideal.Quotient.lift _ s.reduce fun x hx =>
    (s.zero x).mpr (dvd_trans (dvd_pow_self s.T hn.ne') (Ideal.mem_span_singleton.mp hx))

theorem base_cut (hn : 0 < n) (x : R) : s.base hn (s.cut n x) = s.reduce x := rfl

def slice [IsDomain R] (hj : j < n) : Slice (s.Trunc n) F j where
  T := s.cut n s.T
  residue := s.base (Nat.zero_le j |>.trans_lt hj)
  onto := by
    intro y
    obtain ⟨x,rfl⟩ := s.onto y
    exact ⟨s.cut n x,rfl⟩
  zero := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · intro h
      exact map_dvd (s.cut n) ((s.zero y).mp h)
    rintro ⟨d,hd⟩
    rw [hd,map_mul,s.base_cut,(s.zero _).mpr (dvd_refl _),zero_mul]
  cancel := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rintro ⟨d,hd⟩
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective d
    change (s.cut n s.T)^j * s.cut n y = (s.cut n s.T)^(j+1) * s.cut n z at hd
    rw [← map_pow,← map_pow,← map_mul,← map_mul,s.eq] at hd
    have h : s.T^(j+1) ∣ s.T^j*y := by
      have h₁ := dvd_trans (pow_dvd_pow s.T hj) hd
      exact (dvd_sub_left (dvd_mul_right _ _)).mp h₁
    rw [pow_succ] at h
    obtain ⟨z,hz⟩ := h
    exact map_dvd (s.cut n) (show s.T ∣ y from
      ⟨z,mul_left_cancel₀ (pow_ne_zero j s.ne) (hz.trans (mul_assoc ..))⟩)

end Uniform

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
