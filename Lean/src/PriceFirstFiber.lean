import PriceMarkRead
import PriceCombined
namespace Erdos137.Price
open NumberField Erdos137.Relative Erdos364.Relative Finset Module
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section
variable {E F : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] (hF : finrank ℚ F = 2) (v : FinPlace E)
  {r : ℕ} (hr : 3 ≤ r)

def trueFiber (g : Gal(E/F)) : FirstFiber F v :=
  ⟨slotMap v (baseEquiv hF (g,true)),mem_fiber.mpr (slot_fibre hF g v)⟩

theorem trueFiber_bijective : Function.Bijective (trueFiber hF v) := by
  refine (Fintype.bijective_iff_injective_and_card (trueFiber hF v)).mpr ⟨?_,?_⟩
  · intro g h e
    exact congrArg Prod.fst ((baseEquiv hF).injective
      ((slotEquiv v).injective (congrArg Subtype.val e)))
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,Fintype.card_coe,Erdos364.Relative.fiber_card]

theorem core_tag (l : Branch E r) :
    (∃ i : ActiveCore F v, embedCore v hr i = l) ↔
      l.1.val < 4 ∧ ((baseEquiv hF).symm l.2).2 = true := by
  constructor
  · rintro ⟨⟨i,x⟩,rfl⟩
    obtain ⟨g,rfl⟩ := (trueFiber_bijective hF v).2 x
    refine ⟨i.isLt,?_⟩
    change ((baseEquiv hF).symm ((slotEquiv v).symm
      ((slotEquiv v) (baseEquiv hF (g,true))))).2 = true
    simp
  · rintro ⟨hi,hb⟩
    let g := ((baseEquiv hF).symm l.2).1
    have he : (g,true) = (baseEquiv hF).symm l.2 := Prod.ext rfl hb.symm
    refine ⟨(⟨l.1.val,hi⟩,trueFiber hF v g),Prod.ext rfl ?_⟩
    change (slotEquiv v).symm ((slotEquiv v) (baseEquiv hF (g,true))) = l.2
    rw [he,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem core_eq {t : ℝ} (ht : t ≤ 1) (l : Branch E r) :
    core v hr F t l = if ((baseEquiv hF).symm l.2).2 then bandLevel
      (t/(v.resPrime.val:ℝ)^l.1.val) else 0 := by
  by_cases h : ∃ i : ActiveCore F v, embedCore v hr i = l
  · have hb := ((core_tag hF v hr l).mp h).2
    rw [ite_eq_left hb]
    obtain ⟨i,rfl⟩ := h
    exact scatter_apply _ _ (embed_inj v hr) i
  rw [core,scatter,dite_eq_right h]
  split
  next hb =>
    have hl : 4 ≤ l.1.val := le_of_not_gt fun hi => h ((core_tag hF v hr l).mpr ⟨hi,hb⟩)
    have hh : (2:ℝ) ≤ v.resPrime.val := by exact_mod_cast v.resPrime.prop.two_le
    have hn : (16:ℝ) ≤ (v.resPrime.val:ℝ)^l.1.val := by
      calc
        _ = (2:ℝ)^4 := by norm_num
        _ ≤ (v.resPrime.val:ℝ)^4 := pow_le_pow_left₀ (by norm_num) hh _
        _ ≤ _ := pow_le_pow_right₀ (by linarith) hl
    have hh' : t/(v.resPrime.val:ℝ)^l.1.val ≤ 3/25 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    simp [bandLevel,Set.mem_Ioc,hh'.not_gt,show ¬3/10 < t/(v.resPrime.val:ℝ)^l.1.val by linarith]
  rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.core_eq
