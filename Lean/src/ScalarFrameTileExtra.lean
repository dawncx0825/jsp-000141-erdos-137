import ScalarFrameTile

/- Relative saturation of lifts in the presence of a second, fixed
list of readings. Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/JetBounds/Tile.lean (Apache 2.0). -/
namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
  {p : Nat.Primes} {b : Budget p}
  {X Y : ι → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
  (y : ∀ i, Y i → X i) (R : Read L (fun i => Env.atom I (Y i)))

theorem extra_change (A B : BProbe L I X) :
    (A.read y ⊔ R).cost - (B.read y ⊔ R).cost ≤ scale u I (A.defect B) := by
  rw [sub_le_iff_le_add',scale_defect]
  exact ((Probe.read_ub atom_typed A.raw B.raw).sup_right R).cost

theorem extra_upper (A : BProbe L I X) :
    (A.read y ⊔ R).cost - R.cost ≤ scale u I A.cap := by
  simpa only [read_bot,bot_sup_eq,defect_bot] using extra_change y R A ⊥

theorem extra_eq {A B : BProbe L I X} (h : A ≤ B)
    (he : (B.read y ⊔ R).cost - R.cost = scale u I B.cap) :
    (A.read y ⊔ R).cost - R.cost = scale u I A.cap := by
  apply (extra_upper y R A).antisymm
  have hs := extra_change y R B A
  rw [defect_of_ge h,map_sub,← he] at hs
  have hh := (by
    simpa only [sub_sub_sub_cancel_right] using hs :
      ((B.read y ⊔ R).cost - R.cost) - ((A.read y ⊔ R).cost - R.cost) ≤
      ((B.read y ⊔ R).cost - R.cost) - scale u I A.cap)
  rwa [sub_le_sub_iff_left] at hh

theorem extra_sat {A : Strip b → BProbe L I X}
    (h : Curved A) (c : ℝ) (hc : ∀ g, (A g).cap = c * g.area)
    {E : ℝ} (hE : 0 < E)
    (tiny : ∀ (g : Strip b) {D t}, Period p D → g.Flat D t → g.Low E →
      ((A g).read y ⊔ R).cost - R.cost = scale u I (A g).cap)
    {g : Strip b} (hs : g.Simple) :
    ((A g).read y ⊔ R).cost - R.cost = scale u I (A g).cap := by
  obtain ⟨D,hd,ho⟩ := hs
  obtain ⟨f,k,t,_,_,ht,chord,hf,hl⟩ := Strip.reflect ho hE
  have eq : ((A k).read y ⊔ R).cost - R.cost =
      (1-t) • scale u I (A f).cap + t • scale u I (A g).cap := by
    rw [tiny k hd hf hl,hc,hc,hc,← map_smul,← map_smul,← map_add,
      chord.area,smul_eq_mul,smul_eq_mul]
    congr 1
    ring
  apply (extra_upper y R _).antisymm
  by_contra! lt
  refine lt_irrefl _ <| calc
    ((A k).read y ⊔ R).cost - R.cost ≤
        (1-t) • (((A f).read y ⊔ R).cost - R.cost) +
        t • (((A g).read y ⊔ R).cost - R.cost) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sub_add_cancel,one_smul]
      exact sub_le_sub ((h chord y).sup (Read.interp_refl t R) |>.cost chord.1) le_rfl
    _ < ((A k).read y ⊔ R).cost - R.cost := by
      rw [eq]
      exact add_lt_add_of_le_of_lt
        (smul_le_smul_of_nonneg_left (extra_upper y R _) (sub_nonneg.mpr chord.1.2))
        (smul_lt_smul_of_pos_left lt ht)

end
end Erdos137.Scalar.Frame.Cold
