import UpChebPriceRange
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

open NeutralSubstitution (prime_pos)

theorem old_range {D : Band} (i : ↥m.s) (p : Nat.Primes)
    (hp : inRange (m.band i) D p) : p ∈ oldPrimes b D := by
  have hb := zero_lt_one.trans ((m.lt 1 m.start).trans_le (m.top 1 m.start))
  have hx : 1 ≤ D.lo/p.val := (m.ge _ i.property).trans hp.1
  have hy : D.hi/p.val < b := hp.2.trans_le (m.top _ i.property)
  refine mem_oldPrimes.mpr ⟨log_lt_log (div_pos D.pos hb) ?_,log_le_log (prime_pos _) ?_⟩
  · rw [div_lt_iff₀' hb]
    exact D.lt.trans ((div_lt_iff₀ (prime_pos p)).mp hy)
  exact ((one_le_div (prime_pos p)).mp hx).trans D.lt.le

def covered (U : Finset (FinPlace E)) (b : ℝ) (D : Band) : Prop :=
  ∀ v : FinPlace E, v.resPrime ∈ oldPrimes b D → v ∈ U

theorem sparse_at (h : Distribution E) (hk : ∀ g, knots 1 b (V g) ⊆ m.s)
    (hb : ∀ g u, 0 < u → (V g).eval u = 0 ∨ (V g).eval u = 1)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ hg : 0 < g, ∀ᶠ t : ℝ in atTop,
    ∀ U : Finset (FinPlace E), covered U b (logBand hg t) →
    ∃ f : FinPlace E → ℝ, (∀ v, earns m V σ (logBand hg t) v (f v)) ∧
      ((packet hζ 1 b V).R / Fintype.card Gal(E/ℚ) - ε)*g ≤ weighted U f := by
  let φ := fun j => σ * j⁻¹
  have hi : Function.Injective φ := fun _ _ hh => inv_injective (mul_left_cancel hh)
  filter_upwards [old_short m φ (oldOrders m V) h hi he] with g hg
  intro hg'
  filter_upwards [hg hg'] with t ht
  intro U hu
  let C := chosen m φ (exp g) (exp t)
  let r := poleLog (poleOrder m φ (oldOrders m V) (exp g) (exp t))
  let D := logBand hg' t
  refine ⟨fun v => if v ∈ C then r v * D.width else 0,fun v => ?_,?_⟩
  · dsimp only
    split
    · exact earns_at m V σ hg' t (by assumption)
    exact Or.inl rfl
  have hC : C ⊆ U := by
    intro v hv
    obtain ⟨⟨j,i⟩,_,hi⟩ := mem_biUnion.mp hv
    have hx := ((selected_iff ..).mp hi).1
    refine hu v (old_range m i _ ?_)
    rw [inRange,logBand_hi,mul_comm (exp g)]
    exact (cut_iff _ (exp_pos g) (exp_pos t) _).mp hx
  rw [old_orders m V hζ hk hb] at ht
  refine ht.trans_eq ?_
  change weighted C r * D.width = _
  rw [weighted,weighted,sum_mul]
  symm
  refine (sum_subset hC (fun i _ hn => by simp [hn])).symm.trans ?_
  exact sum_congr rfl fun i hi => by simp [hi,mul_assoc]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.sparse_at
