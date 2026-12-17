import ScalarFrameCarryProjection

namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow Jets
open scoped Classical BigOperators
noncomputable section

variable {K I : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Fintype I] {X : I → Type}
  [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
  {P : ∀ i, Shadow.Stage K (A i)} {s : ℝ} {d : Finset I}

/-- Install the auxiliary variables at the indices of d. The original input
is kept at every index, including those for which no circuit has been installed.
Coordinates of send outside d are placeholders and are never read. -/
structure FamilyStep (P : ∀ i, Shadow.Stage K (A i)) (L : ScaledModel v κ)
    (s : ℝ) (d : Finset I) where
  work : Shadow.Stage K (Env.pi A)
  reusable : Reusable work L s
  send : work.Y → ∀ i, (P i).Y
  comm : ∀ z, ∀ i ∈ d, work.proj z i = (P i).proj (send z i)
  rel : ∀ B z z', work.env.rel B z z' ↔
    (Env.pi A).rel B (work.proj z) (work.proj z') ∧
      ∀ i ∈ d, (P i).env.rel B (send z i) (send z' i)
  onto : ∀ (x : ∀ i, X i) (u : ∀ i, (P i).Y),
    (∀ i ∈ d, x i = (P i).proj (u i)) →
    ∃ z, work.proj z = x ∧ ∀ i ∈ d, send z i = u i
  inj : ∀ z z', work.proj z = work.proj z' → (∀ i ∈ d, send z i = send z' i) → z = z'
  seen : ∀ (W : World L.series) (z : W.Val (fun _ => work.Y)),
    W.Sees (work.aux.read L) z →
    ∀ i ∈ d, W.Sees ((P i).aux.read L) (fun j w => send (z j w) i)
  base : work.base = ∑ i ∈ d, (P i).base
  err : work.err = ∑ i ∈ d, (P i).err

namespace FamilyStep

def empty (P : ∀ i, Shadow.Stage K (A i)) (L : ScaledModel v κ) (s : ℝ) :
    FamilyStep P L s ∅ where
  work := Shadow.Stage.start K (Env.pi A)
  reusable := (Portable.start K (Env.pi A) s).at_model L
  send _ i := Classical.ofNonempty
  comm _ _ hi := (notMem_empty _ hi).elim
  rel _ _ _ := ⟨fun h => ⟨h,fun _ hi => (notMem_empty _ hi).elim⟩,And.left⟩
  onto x _ _ := ⟨x,rfl,fun _ hi => (notMem_empty _ hi).elim⟩
  inj _ _ h _ := h
  seen _ _ _ _ hi := (notMem_empty _ hi).elim
  base := by simp [Shadow.Stage.start]
  err := by simp [Shadow.Stage.start]

set_option maxHeartbeats 650000 in
theorem adjoin (r : FamilyStep P L s d) (i : I) (hi : i ∉ d)
    (h : Reusable (P i) L s) : Nonempty (FamilyStep P L s (insert i d)) := by
  have loc : r.work.env.Local (A i) (fun w => r.work.proj w i) :=
    fun _ _ _ he => (r.work.loc he) i
  obtain ⟨q,hq⟩ := h.along loc
  let send (z : q.work.Y) : ∀ j, (P j).Y :=
    Function.update (r.send (q.work.proj z)) i (q.send z)
  have at_i (z : q.work.Y) : send z i = q.send z := Function.update_self ..
  have at_old {j : I} (hj : j ∈ d) (z : q.work.Y) :
      send z j = r.send (q.work.proj z) j :=
    Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
  refine ⟨⟨r.work.join q.work,r.reusable.join hq,send,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z j hj
    change q.work.Y at z
    rcases mem_insert.mp hj with rfl | hj
    · rw [at_i]
      exact q.comm z
    rw [at_old hj]
    exact r.comm _ _ hj
  · intro B z z'
    change q.work.Y at z z'
    change q.work.env.rel B z z' ↔ (Env.pi A).rel B (r.work.proj (q.work.proj z))
      (r.work.proj (q.work.proj z')) ∧ ∀ j ∈ insert i d, (P j).env.rel B (send z j) (send z' j)
    rw [q.rel,r.rel]
    constructor
    · rintro ⟨⟨hx,hy⟩,hi'⟩
      refine ⟨hx,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [at_i,at_i]
        exact hi'
      rw [at_old hj,at_old hj]
      exact hy j hj
    · rintro ⟨hx,hy⟩
      refine ⟨⟨hx,?_⟩,?_⟩
      · intro j hj
        simpa only [at_old hj] using hy j (mem_insert_of_mem hj)
      simpa only [at_i] using hy i (mem_insert_self i d)
  · intro x u hx
    obtain ⟨y,hy,hu⟩ := r.onto x u (fun j hj => hx j (mem_insert_of_mem hj))
    obtain ⟨z,hz,hv⟩ := q.onto y (u i)
      ((congrFun hy i).trans (hx i (mem_insert_self i d)))
    refine ⟨z,(congrArg r.work.proj hz).trans hy,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact (at_i z).trans hv
    rw [at_old hj,hz]
    exact hu j hj
  · intro z z' hx hy
    change q.work.Y at z z'
    refine q.inj z z' (r.inj (q.work.proj z) (q.work.proj z') hx ?_) ?_
    · intro j hj
      simpa only [at_old hj] using hy j (mem_insert_of_mem hj)
    simpa only [at_i] using hy i (mem_insert_self i d)
  · intro W z hz j hj
    change W.Val (fun _ => q.work.Y) at z
    obtain ⟨h₁,h₂⟩ := (sees_steps r.work q.work).mp hz
    rcases mem_insert.mp hj with rfl | hj
    · simpa only [at_i] using (q.see W z hz.assigns).mp h₂
    simpa only [at_old hj] using r.seen W _ h₁ j hj
  · rw [sum_insert hi,add_comm (P i).base]
    exact congrArg₂ (· + ·) r.base q.base
  · rw [sum_insert hi]
    exact congrArg₂ (· + ·) q.err r.err

theorem all_stages (h : ∀ i, Reusable (P i) L s) (d : Finset I) :
    Nonempty (FamilyStep P L s d) := by
  induction d using Finset.induction_on with
  | empty => exact ⟨empty P L s⟩
  | @insert i d hi ih =>
    obtain ⟨r⟩ := ih
    exact r.adjoin i hi (h i)

variable (r : FamilyStep P L s univ)

theorem bijective : Function.Bijective r.send := by
  constructor
  · intro z z' h
    refine r.inj z z' (funext fun i => ?_) (fun i _ => congrFun h i)
    rw [r.comm z i (mem_univ i),r.comm z' i (mem_univ i),h]
  · intro u
    obtain ⟨z,_,hz⟩ := r.onto (fun j => (P j).proj (u j)) u (fun _ _ => rfl)
    exact ⟨z,funext fun i => hz i (mem_univ i)⟩

def equiv : r.work.Y ≃ ∀ i, (P i).Y := Equiv.ofBijective _ r.bijective

theorem iso : r.work.env.IsIso (Env.pi fun i => (P i).env) r.equiv := by
  intro B z z'
  rw [r.rel]
  constructor
  · exact fun h i => h.2 i (mem_univ i)
  intro h
  refine ⟨?_,fun i _ => h i⟩
  intro i
  rw [r.comm z i (mem_univ i),r.comm z' i (mem_univ i)]
  exact (P i).loc (h i)
end FamilyStep

namespace Presentation
variable {Z : I → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
  {B : ∀ i, Env (Z i)} {U : ∀ i, Read L.series (fun _ => B i)}
  {π₀ : ∀ i, Z i → X i}

/-- Install a dependent family, indexed for instance by packet and finite
place. The leaf projection, auxiliary reading and both exact sums are kept. -/
theorem pi_over (p : ∀ i, Presentation (P i) L s (U i))
    (hp : ∀ i, (p i).Over (π₀ i)) :
    ∃ (R : Shadow.Stage K (Env.pi A)) (q : Presentation R L s (Read.pi U)),
      q.Over (fun z i => π₀ i (z i)) ∧
      R.base = ∑ i, (P i).base ∧ R.err = ∑ i, (P i).err := by
  obtain ⟨r⟩ := FamilyStep.all_stages (P:=P) (fun i => (p i).valid) univ
  let e : r.work.Y ≃ ∀ i, Z i := r.equiv.trans (Equiv.piCongrRight fun i => (p i).e)
  have hi : r.work.env.IsIso (Env.pi B) e := by
    intro C z z'
    rw [r.iso C z z']
    exact ⟨fun h i => ((p i).iso C _ _).mp (h i),
      fun h i => ((p i).iso C (r.send z i) (r.send z' i)).mpr (h i)⟩
  have hread : ∀ (W : World L.series) (z : W.Val (fun _ => r.work.Y)),
      W.Sees (r.work.aux.read L) z → W.Sees (Read.pi U) (fun j w => e (z j w)) := by
    intro W z hz
    exact (World.sees_pi (R:=U)).mpr fun i => (p i).seen W _ (r.seen W z hz i (mem_univ i))
  refine ⟨r.work,⟨r.reusable,e,hi,hread⟩,?_,r.base,r.err⟩
  intro y
  funext i
  exact (hp i (r.send y i)).trans (r.comm y i (mem_univ i)).symm
end Presentation

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry

#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.FamilyStep.adjoin
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.FamilyStep.all_stages
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Carry.Presentation.pi_over
