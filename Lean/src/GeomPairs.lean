import GeomPoint
import ContactArch

namespace Erdos137.Relative
open NumberField Real Finset
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable [IsTotallyReal F] [IsTotallyComplex E] [IsGalois F E]

omit [NumberField E] [IsTotallyComplex E] in
/-- The conjugation associated to each embedding fixes the selected base. -/
theorem selected_conjugation (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    [Algebra F E] [IsGalois F E] (φ : E →+* ℂ) :
    ∃! c : Gal(E/F), ComplexEmbedding.IsConj φ c := by
  have he := ComplexEmbedding.isReal_iff.mp
    (IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap F E)))
  have hs : φ.comp (algebraMap F E) =
      (ComplexEmbedding.conjugate φ).comp (algebraMap F E) := he.symm
  obtain ⟨c,hc⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ _ hs
  have h : ComplexEmbedding.IsConj φ c.symm := hc.symm
  exact ⟨c.symm,h,fun _ h' => h'.ext h⟩

/-- Orient each conjugate edge by an arbitrary enumeration. -/
def leaders {G : Type} [Group G] [Fintype G] (c : G) :=
  univ.filter fun g => Fintype.equivFin G g < Fintype.equivFin G (c*g)

private theorem count_leaders {G : Type} [Group G] [Fintype G] (c : G)
    (hc : c ≠ 1) (hi : ∀ g, c*(c*g) = g) :
    2*(leaders c).card = Fintype.card G := by
  let e := Fintype.equivFin G
  let P (g : G) := e g < e (c*g)
  have hswap (g : G) : P (c*g) ↔ ¬ P g := by
    have hne : e g ≠ e (c*g) := by
      intro he
      exact hc (mul_right_cancel (show c*g = 1*g by rw [one_mul]; exact (e.injective he).symm))
    unfold P
    rw [hi,not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left hne.symm)
  have hcard : (univ.filter P).card = (univ.filter (fun g => ¬ P g)).card := by
    apply card_bij' (fun g _ => c*g) (fun g _ => c*g)
    · intro g hg
      exact mem_filter.mpr ⟨mem_univ _,fun h => (hswap g).mp h (mem_filter.mp hg).2⟩
    · intro g hg
      exact mem_filter.mpr ⟨mem_univ _,(hswap g).mpr (mem_filter.mp hg).2⟩
    · exact fun g _ => hi g
    · exact fun g _ => hi g
  have hsum := card_filter_add_card_filter_not (s:=univ) P
  rw [← hcard,card_univ,← two_mul] at hsum
  exact hsum

omit [IsTotallyReal F] [IsGalois F E] in
theorem pair_count {φ : E →+* ℂ} {c : Gal(E/F)} (hc : ComplexEmbedding.IsConj φ c) :
    2 * (leaders c).card = Fintype.card Gal(E/F) := by
  refine count_leaders c ((ComplexEmbedding.isConj_ne_one_iff hc).mpr
    (IsTotallyComplex.complexEmbedding_not_isReal φ)) ?_
  intro g
  exact AlgEquiv.ext fun x => ComplexEmbedding.isConj_apply_apply hc (g x)

omit [IsTotallyReal F] [IsTotallyComplex E] in
theorem selected_count (hF : Module.finrank ℚ F = 2) :
    2 * Fintype.card Gal(E/F) = Module.finrank ℚ E := by
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,
    ← Module.finrank_mul_finrank ℚ F E,hF]

open Erdos137.Mixed

def sameCharge : ℝ :=
  let q : ℝ := 3/25
  let l : ℝ := 3/10
  bandDiagonal q l 1 + bandDiagonal l 1 2 - (1*2/2) * bandGap q l l 1

def pairCharge : ℝ :=
  let q : ℝ := 3/25
  let l : ℝ := 3/10
  (1*1/2)*bandReflection q l q l + (1*2/2)*bandReflection q l l 1 +
    (2*1/2)*bandReflection l 1 q l + (2*2/2)*bandReflection l 1 l 1

theorem charges_eq : sameCharge + pairCharge/2 = archCost := by
  rw [← archIntegral_eq]
  unfold sameCharge pairCharge archIntegral
  dsimp only
  ring

omit [IsTotallyReal F] in
/-- One diagonal/adjacent charge per selected automorphism and one
reflection per unordered conjugate pair, divided by the absolute degree. -/
theorem arch_selected (hF : Module.finrank ℚ F = 2) {φ : E →+* ℂ} {c : Gal(E/F)}
    (hc : ComplexEmbedding.IsConj φ c) :
    ((∑ _g : Gal(E/F), sameCharge) + (∑ _g ∈ leaders c, pairCharge)) /
      (Module.finrank ℚ E : ℝ) = archCost/2 := by
  have h1 : 2*(Fintype.card Gal(E/F):ℝ) = Module.finrank ℚ E := by
    exact_mod_cast selected_count (E:=E) hF
  have h2 : 2*((leaders c).card:ℝ) = Fintype.card Gal(E/F) := by
    exact_mod_cast pair_count hc
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,← charges_eq,
    div_eq_iff (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=E)).ne'),← h1,← h2]
  ring

end
end Erdos137.Relative
#print axioms Erdos137.Relative.selected_conjugation
#print axioms Erdos137.Relative.arch_selected
