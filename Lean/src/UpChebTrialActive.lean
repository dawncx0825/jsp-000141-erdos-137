import UpChebTrialFamily
namespace Erdos137.Calibration.Edge
open NumberField Finset Erdos137.Scalar.Frame Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open scoped Classical BigOperators
noncomputable section
set_option quotPrecheck false
variable {K X Y Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles]
    {P : History G σ → Packets K Λ G (n+n) b}
    {C : Menu K α β σ G (n+n)} {k : Λ → ℕ}
    {B H D top cap : ℝ} {m : SweepScale C k B top cap}
    {a : History G σ} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {A : Env X} {Z : Env Y} {p : Fin G} {t : Fin (n+n)}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
local notation "Rows" => OtherWords (m:=fun _ : Fin G => n+n) p t
local notation "ix" => twinIndex p t
local notation "wd" => fun _ : Fin G => n+n
namespace Trial
variable {x : State K σ G (n+n)}
    {R : ∀ i : σ, RawPacket C k P m (x.basal p i).history}
    (U : ∀ i, Blocks p t A Z (R i)) (s : σ)
local notation "F₁" => fun i => (U i).split
local notation "Q₁" => Split.neighbors F₁ s

open ProbeCalculus.BProbe

theorem Blocks.see {r : RawPacket C k P m a} (V : Blocks p t A Z r)
    {κ : ℝ} (L : ScaledModel m.v κ) (W : World L.series) (w : Y) (j : Λ)
    (y : W.Val (fun _ => X)) (hy : W.Sees ((V.S j).read L) y) :
    W.Sees ((V.split.packets.T j).read L) (fun i z => (y i z,w)) := by
  change W.Sees ((pairedTest (V.S j) (V.T j)).read L) _
  rw [read_paired]
  have hz := W.sees_const ((V.T j).read L) (fun _ => w)
  have hu : W.Assigns (fun _ => A.prod Z) (fun i z => (y i z,w)) :=
    World.assigns_prod.mpr ⟨hy.assigns,hz.assigns⟩
  exact World.sees_sup.mpr ⟨World.sees_left.mpr ⟨hu,hy⟩,World.sees_right.mpr ⟨hu,hz⟩⟩

theorem Blocks.left_value {r : RawPacket C k P m a} (V : Blocks p t A Z r)
    (u : Fin b) (d : Rows × Fin n) (y : X) (z : Y) :
    datum (m:=wd) (V.split.packets.Φ u) (ix (d.1,.inl d.2)) (y,z) = V.active u d y := by
  change splice ix (V.split.f u) (V.split.g u) _ (y,z) = _
  rw [splice_left _ _ _ d]
  exact single (V.active u) d y

theorem active [Fintype σ] [Nonempty σ] [NeZero n]
    (hx : Valid B H p.val x) (hD : 0 ≤ D) (hH : 0 ≤ H) (htop : D+G*H+H ≤ top)
    (cuts : ∀ i, (P (x.basal p i).history).c = (P (x.basal p s).history).c)
    (T : Finset β) (l : β → σ) (q : β → α → Fin n → ℕ)
    (sub : T ⊆ C.R.U) (pos : ∀ a ∈ T, C.R.pos a = p)
    (ask : ∀ a ∈ T, ∀ d ∈ C.R.slots a, ∀ i : Fin n, C.ask a (l a) d (i.castAdd n) = q a d i)
    (j : Λ) :
    Half.ActiveReads p t x D H F₁ s C m.v T l q j := by
  intro κ hκ L u g a ha d hd W y hy i hi
  let w := Classical.arbitrary Y
  have he := (regroup U s (l a)).emits j κ hκ L
  rw [Split.neighbors_at] at he
  have hv := he W _ ((U (l a)).see L W w j y hy) u (laneBase (m:=wd) p t D x.step g + H)
    ⟨add_nonneg (Half.lane_bounds p t x hx hD g).1 hH,
      (add_le_add_left (Half.lane_bounds p t x hx hD g).2 H).trans htop⟩ a (sub ha) d hd
  have hm (v : Rows) : (C.ledger (x.basal p (l a)).history).q a d
      (ix (v,.inl i) (C.R.pos a)) = q a d i := by
    rw [pos a ha]
    change (C.ledger (Function.update x.history p (some (l a)))).q a d
      (plainWords (m:=wd) p t (v,i.castAdd n) p) = _
    rw [Menu.active C x.history p (l a) a (pos a ha),plain_at,ask a ha d hd i]
  let coef := halfCoeffs p t x.mat g (basis (K:=K) i)
  let V := U (l a)
  change Cold.Emits L W (C.R.τ a d) ((P (x.basal p s).history).c u).J
    (Cold.physical m.v.resPrime (C.R.shift a) (C.R.D a d)) (q a d i)
    (laneBase (m:=wd) p t D x.step g + H)
    (fun r z => ∑ b' : Rows × Fin n, coef b' * V.active u b' (y r z))
  rw [← cuts (l a)]
  generalize (univ : Finset (Rows × Fin n)) = set
  induction set using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .tap World.hasTapMod_zero
  | @insert b' set hb ih =>
    simp only [sum_insert hb]
    rcases b' with ⟨v,k'⟩
    by_cases hk : k' = i
    · subst k'
      have hh := hv (ix (v,.inl i)) (hi.trans_eq (hm v).symm)
      rw [hm] at hh
      simp_rw [Blocks.left_value _ _ (v,i)] at hh
      exact .add (.smul hh (coef (v,i))) ih
    have hz : coef (v,k') = 0 := by
      simp [coef,halfCoeffs,basis,Pi.single_eq_of_ne hk]
    simpa only [hz,zero_mul,zero_add] using ih

end Trial
end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.Trial.active
