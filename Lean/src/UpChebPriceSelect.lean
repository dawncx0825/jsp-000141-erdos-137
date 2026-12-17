import UpChebPriceOld
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)


def oldOrders (g : Gal(E/ℚ)) (i : ↥m.s) : ℕ := if i ∈ m.active V g then 1 else 0

def earns (D : Band) (v : FinPlace E) (r : ℝ) : Prop :=
  r = 0 ∨ (r = log v.resPrime.val * D.width ∧ ∃ g, ∃ i ∈ m.active V g,
    frob v = σ * g⁻¹ ∧ inRange (m.band i) D v.resPrime)

theorem old_orders (hk : ∀ g, knots 1 b (V g) ⊆ m.s)
    (hb : ∀ g u, 0 < u → (V g).eval u = 0 ∨ (V g).eval u = 1) :
    allRate m (oldOrders m V) E = (packet hζ 1 b V).R / Fintype.card Gal(E/ℚ) := by
  have h := m.active_rank hζ V hk hb 1 zero_lt_one
  simp only [Band.scale_one,div_one] at h
  rw [allRate,← h,sum_div]
  refine sum_congr rfl fun g _ => ?_
  simp only [nominal,oldOrders,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    ite_mul,zero_mul,one_mul]
  simp [Mesh.active,Finset.sum_filter]

theorem earns_at {g : ℝ} (hg : 0 < g) (t : ℝ) {v : FinPlace E}
    (hv : v ∈ chosen m (fun j => σ * j⁻¹) (exp g) (exp t)) :
    earns m V σ (logBand hg t) v (poleLog
      (poleOrder m (fun j => σ * j⁻¹) (oldOrders m V) (exp g) (exp t)) v *
        (logBand hg t).width) := by
  have hi : Function.Injective (fun j => σ * j⁻¹) :=
    fun _ _ he => inv_injective (mul_left_cancel he)
  obtain ⟨⟨j,i⟩,_,hv⟩ := mem_biUnion.mp hv
  have ha := assigns m (fun j => σ * j⁻¹) (exp g) (exp t) hi
    (one_le_exp_iff.mpr hg.le) (exp_pos t) hv
  simp only [poleLog,poleOrder,indexOf,ha,oldOrders]
  by_cases hp : i ∈ m.active V j
  · obtain ⟨hc,he⟩ := (selected_iff ..).mp hv
    refine Or.inr ⟨by simp [hp],j,i,hp,he,?_⟩
    rw [inRange,logBand_hi,mul_comm (exp g)]
    exact (cut_iff _ (exp_pos g) (exp_pos t) _).mp hc
  exact Or.inl (by simp [hp])

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.old_orders
#print axioms Erdos137.PrimeSplit.earns_at
