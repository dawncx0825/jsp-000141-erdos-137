import JSP300.ArchRootProjection
import Mathlib.Algebra.Polynomial.Roots

namespace Erdos364.ArchRoot
open Polynomial Finset

variable {n : ℕ} {z I : ℂ}
variable {ι : Type*} [Fintype ι] {t : ι → ℂ}

/-- Twelve distinct values of the split ratio exhaust the degree-twelve cover. -/
theorem exhaustive (hc : Fintype.card ι = 12) (ht : Function.Injective t)
    (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6)
    (hz : z^12-1 = 2*I*n*z^6) : ∃ i, t i = z := by
  classical
  let p : ℂ[X] := X^12-1-C (2*I*n)*X^6
  have hp : p ≠ 0 := by
    intro h
    have h0 := congrArg (eval 0) h
    norm_num [p] at h0
  let s := univ.image t
  have hs : ∀ x ∈ s, eval x p = 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [p,he]
  have hn : p.natDegree ≤ s.card := by
    rw [show s.card = 12 by unfold s; rw [card_image_of_injective _ ht,card_univ,hc]]
    unfold p
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_sub_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans (by simp))
  have heq := roots_eq_of_natDegree_le_card_of_ne_zero hs hn hp
  have hm : z ∈ p.roots := (mem_roots hp).mpr (by simp [IsRoot,p,hz])
  rw [heq] at hm
  simpa [s] using hm

theorem perm_of_symmetry (hc : Fintype.card ι = 12) (ht : Function.Injective t)
    (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6) {f : ℂ → ℂ} (hf : Function.Injective f)
    (hs : ∀ i, (f (t i))^12-1 = 2*I*n*(f (t i))^6) :
    ∃ perm : Equiv.Perm ι, ∀ i, t (perm i) = f (t i) := by
  choose u hu using fun i => exhaustive hc ht he (hs i)
  have h : Function.Injective u := by
    intro i j h
    apply ht
    apply hf
    rw [← hu,← hu,h]
  exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp h),hu⟩

theorem full_frame_zero (hc : Fintype.card ι = 12) (ht : Function.Injective t)
    (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6) : frameOff t = 0 := by
  obtain ⟨perm,hp⟩ := perm_of_symmetry hc ht he (f := fun x => -x) neg_injective
    (by
      intro i
      rw [show (-t i)^12=(t i)^12 by ring,show (-t i)^6=(t i)^6 by ring]
      exact he i)
  exact frame_zero (ω:=-1) (by simp) (by norm_num) perm (by simpa using hp)

theorem inverse_conj (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    ((star z)⁻¹)^12-1 = 2*I*n*((star z)⁻¹)^6 := by
  have hI : star I = -I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hi.trans Complex.I_sq.symm) with rfl|rfl <;>
      simp
  have hz : z ≠ 0 := by intro h; rw [h] at he; norm_num at he
  have hz' : star z ≠ 0 := by simpa using hz
  have h := congrArg star he
  simp only [star_sub,star_one,star_pow,star_mul,star_ofNat,star_natCast,hI] at h
  field_simp
  linear_combination -h

theorem full_diagonal [Nonempty ι] (hc : Fintype.card ι = 12) (ht : Function.Injective t)
    (hi : I^2 = -1) (he : ∀ i, (t i)^12-1 = 2*I*n*(t i)^6) :
    ((2:ℝ)/Fintype.card ι) * ∑ i, top (t i) = 1 ∧
    ((2:ℝ)/Fintype.card ι) * ∑ i, bottom (t i) = 1 := by
  have hne (i : ι) : t i ≠ 0 := by
    intro h
    have he' := he i
    rw [h] at he'
    norm_num at he'
  obtain ⟨perm,hp⟩ := perm_of_symmetry hc ht he (f:= fun x => (star x)⁻¹)
    (fun _ _ h => star_injective (inv_injective h)) (fun i => inverse_conj hi (he i))
  exact diagonal hne perm hp

end Erdos364.ArchRoot
