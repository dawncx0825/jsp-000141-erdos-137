import ScalarFrameFoldJoin

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {α : Type} (S : Finset α)
  (m : α → ℕ) (j : ℕ) (g : α → Strip b)
  (hm : ∀ i ∈ S, m i ≤ b.shifts) (hj : j ≤ b.n)
  (hd : (S : Set α).Pairwise fun i k => Disjoint (g i) (g k))

theorem lift_chord {X Y : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (y : ∀ i, Y i → X i) (R : Read L (fun i => Env.atom I (Y i)))
    {A B : BProbe L I X} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (he : B.cap = t * A.cap)
    (hc : Read.Interp t ⊥ (A.read y) (B.read y))
    (hl : (B.read y ⊔ R).cost - R.cost = scale u I B.cap) :
    (A.read y ⊔ R).cost - R.cost = scale u I A.cap := by
  apply (extra_upper y R _).antisymm
  by_contra! lt
  have h := ((hc.sup (Read.interp_refl _ R)).cost ⟨ht.le,ht'⟩)
  rw [bot_sup_eq,sub_smul,one_smul] at h
  have h' : (B.read y ⊔ R).cost - R.cost ≤ t • ((A.read y ⊔ R).cost - R.cost) := by
    rw [smul_sub,sub_le_iff_le_add']
    simpa only [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using h
  rw [hl,he,← smul_eq_mul,map_smul] at h'
  exact (smul_lt_smul_of_pos_left lt ht).not_ge h'

include hm hj hd in
theorem folded_lift {G : Strip b} (hs : G.Simple) (hg : ∀ i ∈ S, g i ≤ G)
    {Z : Type} [Finite Z] [Nonempty Z]
    (y : ModO K (p.val^j) × Z → 𝓞 K) (hy : ∀ x, modO _ (y x) = x.1)
    (R : Read L (fun _ => Env.atom I Z)) {A : BProbe L I T.X}
    (ha : A ≤ folded T I S m j g) :
    ((A.pull T.lit).read (fun _ x => modO _ (y x)) ⊔
      R.comap (fun _ => Prod.snd)).cost - R.cost = scale u I A.cap := by
  have hR := project_cost (Y:=ModO K (p.val^j)) ⊥ R
  simp only [read_bot,bot_sup_eq,cap_bot,map_zero,zero_add] at hR
  have hl := high_with_aux T I (Nat.zero_le _) hj y hy R hs
    (folded_small T I S m j g hm hg)
  rw [read_pull,← hR] at hl ⊢
  refine extra_eq _ _ ha ?_
  exact lift_chord I _ _ (ratio_pos b) (ratio_unit b).2
    (folded_cap T I S m j g hm hj hd)
    (folded_interp T I S m j g _) hl

end
end Erdos137.Scalar.Frame.Cold
