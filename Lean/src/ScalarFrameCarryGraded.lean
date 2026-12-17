import ScalarFramePriorPrefix
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


/-- Projection at a digit. Works in a DVR or in a sufficiently long truncated ring. -/
structure Slice (R F : Type) [CommRing R] [Field F] (j : ℕ) where
  T : R
  residue : R →+* F
  onto : Function.Surjective residue
  zero : ∀ x, residue x = 0 ↔ T ∣ x
  cancel : ∀ x, T^(j+1) ∣ T^j*x → T ∣ x

namespace Slice
variable {j : ℕ} (s : Slice R F j)

abbrev Q := R ⧸ Ideal.span {s.T^(j+1)}
def proj : R →+* s.Q := Ideal.Quotient.mk _
def layer : R →+ s.Q := s.proj.toAddMonoidHom.comp (AddMonoidHom.mulLeft (s.T^j))

theorem layer_zero (x : R) : s.layer x = 0 ↔ s.residue x = 0 := by
  change Ideal.Quotient.mk _ (s.T^j*x) = _ ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,s.zero]
  exact ⟨s.cancel x,fun h => by rw [pow_succ]; exact mul_dvd_mul_left _ h⟩

def inject : F →+ s.Q :=
  s.residue.toAddMonoidHom.liftOfSurjective s.onto ⟨s.layer,by
    intro x hx
    exact (s.layer_zero x).mpr hx⟩

theorem inject_apply (x : R) : s.inject (s.residue x) = s.proj (s.T^j*x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

theorem inj : Function.Injective s.inject := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := s.onto x
  rw [s.inject_apply] at hx
  exact (s.layer_zero y).mp hx

theorem drop {k : ℕ} (hk : j < k) (x : R) : s.proj (s.T^k*x) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    (dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _))

end Slice

def sliceOfDomain [IsDomain R] (j : ℕ) (T : R) (ht : T ≠ 0) (r : R →+* F)
    (hr : Function.Surjective r) (hz : ∀ x, r x = 0 ↔ T ∣ x) : Slice R F j where
  T := T
  residue := r
  onto := hr
  zero := hz
  cancel := by
    intro x h
    rw [pow_succ] at h
    obtain ⟨y,hy⟩ := h
    exact ⟨y,mul_left_cancel₀ (pow_ne_zero j ht) (hy.trans (mul_assoc ..))⟩

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
