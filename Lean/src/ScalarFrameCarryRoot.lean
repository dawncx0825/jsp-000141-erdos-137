import ScalarFrameCarryModel
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.AdjoinRoot
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Root
open _root_.Polynomial

variable (s : Uniform R F) {n : ℕ}

def poly (n : ℕ) := (X : R[X])^n - C s.T
abbrev Ext (n : ℕ) := AdjoinRoot (poly s n)
def root (n : ℕ) := AdjoinRoot.root (poly s n)
def embed (n : ℕ) := AdjoinRoot.of (poly s n)

theorem pow (n : ℕ) : root s n ^ n = embed s n s.T := by
  have h := AdjoinRoot.mk_self (f:=poly s n)
  change AdjoinRoot.mk (poly s n) (X^n - C s.T) = 0 at h
  rw [map_sub,map_pow,sub_eq_zero] at h
  exact h

theorem positive [IsDomain R] (hn : 0 < n) : 0 < (poly s n).degree := by
  rw [poly,degree_X_pow_sub_C hn]
  exact_mod_cast hn

theorem ne [IsDomain R] (hn : 0 < n) : root s n ≠ 0 := by
  intro h
  have he := pow s n
  rw [h,zero_pow hn.ne'] at he
  have hi : Function.Injective (embed s n) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (positive s hn).ne'
  exact s.ne (hi (he.symm.trans (map_zero _).symm))

def red (hn : 0 < n) : Ext s n →+* F := AdjoinRoot.lift s.reduce 0 (by
  have h := (s.zero s.T).mpr (dvd_refl _)
  simp [poly,hn.ne',h])

theorem red_embed (hn : 0 < n) (x : R) : red s hn (embed s n x) = s.reduce x :=
  AdjoinRoot.lift_of _

theorem shadow (hn : 0 < n) : red s hn (root s n) = 0 := AdjoinRoot.lift_root _

theorem onto (hn : 0 < n) : Function.Surjective (red s hn) := by
  intro x
  obtain ⟨z,rfl⟩ := s.onto x
  exact ⟨_,red_embed s hn z⟩

theorem decompose (n : ℕ) (x : Ext s n) :
    ∃ y : R, root s n ∣ x - embed s n y := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨p.coeff 0,?_⟩
  have hh := map_dvd (AdjoinRoot.mk (poly s n)) p.X_dvd_sub_C
  rw [map_sub] at hh
  exact hh

theorem ker (hn : 0 < n) (x : Ext s n) : red s hn x = 0 ↔ root s n ∣ x := by
  constructor
  · intro h
    obtain ⟨y,z,hz⟩ := decompose s n x
    have e := congrArg (red s hn) hz
    rw [map_sub,h,red_embed,map_mul,shadow,zero_mul,zero_sub,neg_eq_zero] at e
    have h₀ := map_dvd (embed s n) ((s.zero y).mp e)
    rw [← pow s n] at h₀
    exact (dvd_sub_left (dvd_trans (dvd_pow_self _ hn.ne') h₀)).mp ⟨z,hz⟩
  rintro ⟨y,rfl⟩
  rw [map_mul,shadow,zero_mul]

def uniform [IsDomain R] (hn : 0 < n) : Uniform (Ext s n) F :=
  ⟨root s n, ne s hn,red s hn,onto s hn,ker s hn⟩
end Root

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
