import RelativeFiber
import OAI.NumberTheory.Beal.JetBounds.Jet

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {b : Budget p}
  {Q : Prism p E} (T : Frame L Q b) (I : Sector)
  {a d : Q.R} {m j : ℕ} {g h : Strip b}

def block (d : Q.R) (m j : ℕ) (g : Strip b) : BProbe L I T.X :=
  T.C.star (d^j) (T.block I m j g)

theorem le_block (d : Q.R) (m j : ℕ) (g : Strip b) :
    block T I d m j g ≤ T.F I g :=
  (T.C.star_le (T.stable_block I m j g) _).trans (T.block_le I m j g)

theorem cancel (hs : Q.xi m = a*d) (g : Strip b) :
    T.C.star a (block T I d m 2 g) = block T I d m 1 g := by
  rw [block,← Coeff.star_mul,sq,mul_assoc, mul_comm d a,← hs,mul_comm d,Coeff.star_mul,
    T.cancel_block,block,pow_one]

theorem as_ker (hs : Q.xi m = a*d) (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    block T I d m j g = T.C.ker (a^j) (T.F I g) := by
  rw [block,Frame.block,← Coeff.star_mul]
  exact ((T.full I hm g).ker_factor (by have := b.big; omega : 2*j ≤ b.n)
    (by rw [← mul_pow,mul_comm d,← hs])).symm

theorem first (hs : Q.xi m = a*d) (hm : m ≤ b.shifts) (g : Strip b) :
    block T I d m 1 g = T.C.ker a (T.F I g) := by
  rw [as_ker T I hs hm (by decide),pow_one]

theorem kill (hs : Q.xi m = a*d) (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star a (block T I d m 1 g) = ⊥ := by
  rw [first T I hs hm,Coeff.kill_ker]

theorem first_cap (hs : Q.xi m = a*d) (hm : m ≤ b.shifts) {s : Finset (E →+* ℂ_[p])}
    (ha : Associated (∏ σ ∈ s, Q.eta (m,σ)) a) (g : Strip b) :
    (block T I d m 1 g).cap = s.card*g.area := by
  have hk : T.C.ker a (T.F I g) =
      T.C.ker (∏ σ ∈ s, Q.eta (m,σ)) (T.F I g) :=
    le_antisymm (T.C.ker_dvd ha.symm.dvd _) (T.C.ker_dvd ha.dvd _)
  have hd : (∏ σ ∈ s, Q.eta (m,σ)) ∣ Q.xi m ^ 1 := by
    rw [pow_one,hs]
    exact ha.dvd.trans (dvd_mul_right ..)
  rw [first T I hs hm,hk,Coeff.cap_ker,
    (T.full I hm g).loss_prod_eq_of_dvd (by have := b.big; omega : 2*1 ≤ b.n) _ _ hd]
  simp only [T.loss_eta I (s:=(m,_)) hm,Finset.sum_const,nsmul_eq_mul]

theorem mixed_cap (hs : Q.xi m = a*d) (hm : m ≤ b.shifts) {s : Finset (E →+* ℂ_[p])}
    (ha : Associated (∏ σ ∈ s, Q.eta (m,σ)) a) (hh : h ≤ g) :
    (block T I d m 1 g ⊔ block T I d m 2 h).cap = s.card * (g.area + h.area) := by
  have hf := first T I hs hm g
  rw [← T.C.cap_add a,T.C.ker_interval (hf.symm.trans_le le_sup_left) ?_,
    ← hf,Coeff.star_sup,kill T I hs hm,cancel T I hs,bot_sup_eq,
    first_cap T I hs hm ha,first_cap T I hs hm ha,mul_add,add_comm]
  exact sup_le (le_block T I d m 1 g) ((le_block T I d m 2 h).trans (T.F_mono I hh))

theorem over_quadratic {F : Type} [Field F] [NumberField F] [Algebra F E]
    [FiniteDimensional F E] {P : Prism p F} (A : Along (algebraMap F E) P Q)
    (hF : Module.finrank ℚ F = 2) {φ ψ : F →+* ℂ_[p]}
    (hne : φ ≠ ψ) (hpair : ∀ σ, σ = φ ∨ σ = ψ) (hm : m ≤ b.shifts) (hh : h ≤ g) :
    (block T I (A.factor m ψ) m 1 g ⊔ block T I (A.factor m ψ) m 2 h).cap =
      Module.finrank F E * (g.area + h.area) := by
  rw [mixed_cap T I (A.split m hne hpair) hm (A.associated_factor hF m φ) hh,
    fiber_card]

end Erdos364.Relative
