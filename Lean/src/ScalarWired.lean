import ScalarTriangle
import ScalarNetwork

namespace Erdos137.Scalar.Sink
open Module Submodule LinearMap
noncomputable section
variable {K S : Type} [Field K]

structure Wired (K S : Type) [Field K] (xs ys : List (S → ℕ)) (n : ℕ)
    extends Circuit K S xs ys n where
  triangular : ∀ s, Triangular (L s) a b (xs.map (fun p => scalar K p s))
    (ys.map (fun p => scalar K p s))

namespace Wired
theorem start (p : S → ℕ) : Nonempty (Wired K S [p] [p] 0) := by
  have hr := (Chain.device_start (scalar K p)).route
  rw [Chain.output_start] at hr
  exact ⟨{ U := K
           L := scalar K p
           a := [LinearMap.id]
           b := [LinearMap.id]
           card := rfl
           direct := by simp
           input := hr
           output := hr
           bound := by simp
           triangular := fun s => Triangular.single (scalar K p s) }⟩

theorem insert {ts xs ys : List (S → ℕ)} {p : S → ℕ} {n : ℕ}
    (h : Nonempty (Wired K S ts (xs ++ p :: ys) n)) (q : S → ℕ) :
    Nonempty (Wired K S (ts ++ [q]) (xs ++ (p ⊔ q) :: (p ⊓ q) :: ys) (n+1)) := by
  obtain ⟨D⟩ := h
  have hr := D.output
  rw [List.map_append,List.map_cons] at hr
  obtain ⟨M,f,gs,hs,hfs,ho,he,hl,ht⟩ := Route.focus _ _ _ hr
  let A : Chain K K (S × ℕ) := {
    U := D.U, P := M, read := f, onto := ho, input := D.L }
  have hp : A.Device gs hs (xs.map (scalar K)) (ys.map (scalar K)) := ⟨hl,ht⟩
  have hr' := (hp.lower (scalar K q)).route
  have hA : A.output = scalar K p := funext he
  have hmain : (A.lower (scalar K q)).output = scalar K (p ⊓ q) := by
    funext s
    rw [Chain.output_lower,hA,scalar_min]
  have haux : Chain.residue A.output (false,scalar K q) = scalar K (p ⊔ q) := by
    rw [hA]
    exact funext (scalar_max p q)
  rw [hmain,haux,List.append_assoc,List.singleton_append] at hr'
  have hin := Chain.incoming D.input (scalar K q)
  refine ⟨{ U := D.U × K
            L := fun s => (D.L s).prod (scalar K q s)
            a := Chain.carry D.a ++ [LinearMap.snd K D.U K]
            b := ((Chain.carry gs ++ [f.coprod (-LinearMap.id)]) ++
              f.comp (LinearMap.fst K D.U K) :: Chain.carry hs)
            card := by simp [Chain.carry,D.card]
            direct := ?_
            input := by rw [List.map_append,List.map_singleton]; exact hin
            output := by rw [List.map_append,List.map_cons,List.map_cons]; exact hr'
            bound := ?_
            triangular := ?_ }⟩
  · intro s
    rintro ⟨x,y⟩
    rw [List.zip_append (show (Chain.carry D.a).length = ts.length by simp [Chain.carry,D.card])]
    simp only [Chain.carry,List.zip_map_left,List.forall_mem_append,List.forall_mem_map]
    simp [D.direct]
  · intro e x
    obtain ⟨x,y⟩ := x
    have hz := D.bound e x
    rw [hfs] at hz
    rw [Chain.work_append e (Chain.carry D.a),Chain.work_carry,Chain.work_cons,
      Chain.work_nil,add_zero,LinearMap.snd_apply,pow_succ]
    have hn := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := n))
      (e.nonneg y)
    linarith only [hn,hz,Chain.lower_norm e gs hs f x y]
  
  intro s
  have ht := D.triangular s
  rw [hfs,List.map_append,List.map_cons] at ht
  have ht' : Triangular (A.input s) D.a (gs ++ A.read :: hs)
      (ts.map (fun p => scalar K p s))
      (xs.map (fun p => scalar K p s) ++ A.output s :: ys.map (fun p => scalar K p s)) := by
    rw [hA]
    exact ht
  have hp : A.output s ≤ scalar K q s ∨ scalar K q s ≤ A.output s := by
    rw [hA]
    unfold scalar
    split_ifs <;> simp
  have hm := Chain.triangular_step ht' hl
    (by rw [List.length_map,hl.length,List.length_map]) (scalar K q s) hp false
  rw [hA,scalar_max,scalar_min] at hm
  rw [List.map_append,List.map_singleton,List.map_append,List.map_cons,List.map_cons,
    List.append_assoc,List.singleton_append]
  exact hm

end Wired
end
end Erdos137.Scalar.Sink

namespace Erdos137.Scalar.Sink
open Module Submodule
noncomputable section
variable {K S J X : Type} [Field K]
  {ts xs ys : List (S ⊕ X → ℕ)} {n : ℕ}

namespace Phase
variable (P : Phase S J X)

theorem wire (w k : ℕ)
    (h : Nonempty (Wired K (S ⊕ X) ts (xs ++ P.current w 0 :: ys) n)) :
    Nonempty (Wired K (S ⊕ X) (ts ++ P.feeds w k)
      ((xs ++ P.outputs w k) ++ P.current w k :: ys) (n+k)) := by
  induction k with
  | zero => simpa [feeds,outputs] using h
  | succ k ih =>
    have hm : P.current w k ⊓ P.fresh w k = P.current w (k+1) :=
      funext fun z => (P.exchange w k z).1
    have hx : P.current w k ⊔ P.fresh w k = P.spare w k :=
      funext fun z => (P.exchange w k z).2
    have he := Wired.insert (xs := xs ++ P.outputs w k) (ys := ys) ih (P.fresh w k)
    rw [hm,hx] at he
    simpa [feeds,outputs,List.range_succ,List.append_assoc,Nat.add_assoc] using he

end Phase

namespace Flow
variable (P : Flow S J X)

theorem wire (w k : ℕ) (hk : ∀ j, P.a j ≤ k*w)
    (h : Nonempty (Wired K (S ⊕ X) ts (xs ++ P.inlet :: ys) n)) :
    Nonempty (Wired K (S ⊕ X) (ts ++ P.inputs w k)
      (xs ++ P.residues w k ++ ys) (n+2*k)) := by
  rw [← P.start w] at h
  have h1 := P.toPhase.wire w k (xs := xs) (ys := ys) h
  rw [P.middle w k hk] at h1
  have h2 := P.lower.wire w k (xs := xs ++ P.outputs w k) (ys := ys) h1
  rw [P.stop_at w k hk] at h2
  simpa [inputs,residues,List.append_assoc,two_mul,Nat.add_assoc] using h2

end Flow
end
end Erdos137.Scalar.Sink

namespace Erdos137.Scalar.Sink.Request
noncomputable section
variable {K S J X : Type} [Field K] (R : Request S J X)

theorem source_wire (w k : ℕ) (h : 2*R.Z ≤ k*w) :
    Nonempty (Wired K (S ⊕ X) (R.inputs w k)
      (R.residues w k ++ [R.sink.inlet]) (4*k+2)) := by
  have ha : R.coreZ ⊔ R.highPacket = R.first.inlet := funext (fun x => (R.first_step x).2)
  have hb : R.coreZ ⊓ R.highPacket = R.carry := funext (fun x => (R.first_step x).1)
  have hc : R.carry ⊔ R.lowPacket = R.second.inlet := funext (fun x => (R.second_step x).2)
  have hd : R.carry ⊓ R.lowPacket = R.sink.inlet := funext (fun x => (R.second_step x).1)
  have h1 := Wired.insert (p := R.coreZ) (xs := []) (ys := [])
    (Wired.start (K := K) R.coreZ) R.highPacket
  rw [ha,hb] at h1
  have h2 := Wired.insert (p := R.carry) (xs := [R.first.inlet]) (ys := []) h1 R.lowPacket
  rw [hc,hd] at h2
  have h3 := R.first.wire w k (xs := []) (ys := [R.second.inlet,R.sink.inlet])
    (fun _ => show R.Z ≤ k*w by omega) h2
  have h4 := R.second.wire w k (xs := R.first.residues w k) (ys := [R.sink.inlet])
    (fun j => (R.cap_second j).trans h) h3
  rw [show 4*k+2 = 0+1+1+2*k+2*k by omega]
  exact h4

theorem sink_wire (w k : ℕ) (h : 2*R.Z ≤ k*w) :
    Nonempty (Wired K (S ⊕ X) (R.sink.inlet :: R.sink.inputs w k)
      (R.sink.residues w k) (2*k)) := by
  have hs := R.sink.wire w k (xs := []) (ys := []) (fun j =>
    (R.cap j).trans (show R.Z ≤ k*w by omega)) (Wired.start (K := K) R.sink.inlet)
  simpa using hs

end
end Erdos137.Scalar.Sink.Request
