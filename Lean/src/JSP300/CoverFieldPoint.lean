import JSP300.ArchRoot
import JSP300.CoverFieldComplex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Erdos364.CoverField
open NumberField InfinitePlace
open scoped ComplexConjugate
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {r ζ I z : K} {n : ℕ}

abbrev base (r : K) := IntermediateField.adjoin ℚ ({r} : Set K)

abbrev point (r q : K) := IntermediateField.adjoin (base r) ({q} : Set K)

lemma coord_eq (hn : 1 < n) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    (r ζ : K) : ((ζ*z+r-ζ)/(z+1))*(z+1) = ζ*z+r-ζ := by
  apply div_mul_cancel₀
  intro h
  have hz : z = -1 := by linear_combination h
  have hI : I ≠ 0 := by intro h'; rw [h'] at hi; norm_num at hi
  have hN : (n:K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [hz] at he
  norm_num [hI,hN] at he

private lemma conj_neg {a : ℂ} (ha : a^2 = -1) : conj a = -a := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans Complex.I_sq.symm) with rfl|rfl <;> simp

lemma coord_nonreal {a b i w q : ℂ} (hn : 1 < n) (ha : a^2 = 3)
    (hb : b^2-a*b+1 = 0) (hi : i^2 = -1) (hw : w^12-1 = 2*i*n*w^6)
    (he : q*(w+1) = b*w+a-b) (har : conj a = a) : conj q ≠ q := by
  intro hqr
  have h1 : (2*b-a)^2 = -1 := by linear_combination ha+4*hb
  have hc := conj_neg h1
  have h2 : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by ring,map_add,map_one]
  rw [map_sub,map_mul,h2,har] at hc
  have hconj : conj (b-q) = a-b-q := by
    rw [map_sub,hqr]
    linear_combination hc/2
  have heq : (b-q)*w = -(a-b-q) := by linear_combination -he
  have hne : b-q ≠ 0 := by
    intro hz
    have h0 : a-b-q = 0 := by rw [← hconj,hz,map_zero]
    have : 2*b-a = 0 := by linear_combination hz-h0
    rw [this] at h1
    norm_num at h1
  have h := congrArg norm heq
  rw [norm_mul,norm_neg,← hconj,Complex.norm_conj] at h
  exact ArchRoot.norm_ne_one hn hi hw
    (mul_left_cancel₀ (norm_pos_iff.mpr hne).ne' (by simpa using h))

/-- A real place of the descended field would make the split ratio have
modulus one after extending its embedding to the ambient field. -/
theorem point_complex (hn : 1 < n) (hr : r^2 = 3) (hζ : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6) :
    IsTotallyComplex (point r ((ζ*z+r-ζ)/(z+1))) := by
  let q := (ζ*z+r-ζ)/(z+1)
  let E := point r q
  have hrE : r ∈ E := by
    let a : base r := ⟨r,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
    exact E.algebraMap_mem a
  have hqE : q ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  constructor
  intro v
  rw [← not_isReal_iff_isComplex]
  intro hv
  let ρ : E →+* ℂ := Complex.ofRealHom.comp (embedding_of_isReal hv)
  let : Algebra E ℂ := ρ.toAlgebra
  let f : K →ₐ[E] ℂ := IsAlgClosed.lift
  have real (x : K) (hx : x ∈ E) : conj (f x) = f x := by
    have hfx : f x = ρ ⟨x,hx⟩ := f.commutes ⟨x,hx⟩
    rw [hfx]
    exact Complex.conj_ofReal _
  apply coord_nonreal (a:=f r) (b:=f ζ) (i:=f I) (w:=f z) (q:=f q)
    hn _ _ _ _ _ (real r hrE) (real q hqE)
  · rw [← map_pow,hr,show (3:K)=1+1+1 by ring,map_add,map_add,map_one]; ring
  · simpa only [map_add,map_sub,map_pow,map_mul,map_one,map_zero] using congrArg f hζ
  · rw [← map_pow,hi,map_neg,map_one]
  · have h2 : f 2 = 2 := by rw [show (2:K)=1+1 by ring,map_add,map_one]; ring
    simpa only [map_pow,map_sub,map_mul,map_one,map_natCast,h2] using congrArg f he
  · simpa only [map_mul,map_add,map_sub,map_one] using congrArg f (coord_eq hn hi he r ζ)

end
end Erdos364.CoverField
