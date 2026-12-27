import Proofs.Combinatorics.GNRSRouteInitial

/-!
# Reaching the interior without any other fixed label

On a path between partner targets some vertex must reach I,
otherwise the two arms and that path would contradict hotness.
Deleting the final vertex of a simple such path gives the protected
continuation needed in the cyclic-order argument.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set Mark List

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {I : Set V} {r : Mark M → V}
  {i j : Mark M}

namespace Initial

lemma off (A : Initial H f M U r) (s : Band G H I f) (i) : r i ∉ I :=
  Set.disjoint_left.mp ((A.paths.arm i).outer s) (A.paths.arm i).line.start

lemma feet (A : Initial H f M U r) (s : Band G H I f) (i) :
    A.paths.foot i = i.val :=
  s.inj ((A.paths.foot_eq i).trans (A.port i))

lemma separate (A : Initial H f M U r) (ne : i ≠ j) : r i ≠ r j := by
  intro eq
  apply Set.disjoint_left.mp (A.paths.apart i j ne) (A.paths.arm i).line.start
  rw [eq]
  exact (A.paths.arm j).line.start

lemma must_enter (A : Initial H f M U r) (w : Packing G H f M U)
    (m : Crooked M) (s : Band G H I f) (eq : owner j = owner i) (ne : i ≠ j)
    {C : Set V} (sub : C ⊆ (U (owner i)).core) (c : (G.induce C).Connected)
    (hi : r i ∈ C) (hj : r j ∈ C) : (C ∩ I).Nonempty := by
  by_contra fail
  have pj := endpt j
  have sj := A.sub j
  rw [eq] at pj sj
  apply (w.hot m s _ (mem i)).cross m.toMatching (mem i) (endpt i) pj
    (fun e => ne (Subtype.ext e))
  have path : Via G ((U (owner i)).body \ I) (r i) (r j) :=
    Via.along c (fun y hy => ⟨(w.holds _ (mem i)).inside (sub hy),
      fun h => fail ⟨y,hy,h⟩⟩) hi hj
  have left := (A.paths.arm i).via s (A.port i) (A.sub i) (A.paths.arm i).line.start
  have right := (A.paths.arm j).via s (A.port j) sj (A.paths.arm j).line.start
  exact (left.trans path).trans right.symm

/-- Keep a proper initial segment on the core, up to its first
contact with I or later, but before the opposite target. -/
lemma reach (A : Initial H f M U r) (w : Packing G H f M U)
    (m : Crooked M) (s : Band G H I f) (eq : owner j = owner i) (ne : i ≠ j) :
    ∃ z ∈ I, Via G ((U (owner i)).core \ {r j}) (r i) z := by
  have q := A.place j
  rw [eq] at q
  obtain ⟨P,c,sub⟩ := (Via.along (w.holds _ (mem i)).conn Subset.rfl (A.place i) q).line
  obtain ⟨z,hz,t⟩ := A.must_enter w m s eq ne sub c.conn c.start c.finish
  obtain ⟨L,rfl⟩ := c.last
  have left (x : V) (hx : x ∈ L ++ [r j]) (n : x ≠ r j) : x ∈ L :=
    (List.mem_append.mp hx).resolve_right (fun e => n (List.mem_singleton.mp e))
  have a := left _ c.start (A.separate ne)
  have b := left _ hz (fun e => A.off s j (e ▸ t))
  refine ⟨z,t,Via.along (chain_connected c.chain.left_of_append
    (List.ne_nil_of_mem a)) ?_ a b⟩
  exact fun _ k => ⟨sub (List.mem_append.mpr (.inl k)),
    fun e => c.nd.disjoint k (List.mem_singleton.mpr e)⟩

/-- A protected continuation can avoid the target of any other
specified label. -/
theorem tails (A : Initial H f M U r) (w : Packing G H f M U)
    (m : Crooked M) (s : Band G H I f) : Tails G I (targets M U) r := by
  intro i j ne
  by_cases e : owner i = owner j
  · obtain ⟨z,hz,v⟩ := A.reach w m s e ne.symm
    exact ⟨z,hz,v.mono fun _ h => ⟨⟨owner j,mem j,h.1⟩,h.2⟩⟩
  obtain ⟨l,eq,d⟩ := partner m.toMatching j
  obtain ⟨z,hz,v⟩ := A.reach w m s eq d.symm
  refine ⟨z,hz,v.mono ?_⟩
  intro x h
  refine ⟨⟨owner j,mem j,h.1⟩,?_⟩
  intro eq'
  have off := Set.disjoint_left.mp (w.apart _ (mem i) _ (mem j) e)
    ((w.holds _ (mem i)).inside (A.place i))
  change x = r i at eq'
  exact off ((w.holds _ (mem j)).inside (eq' ▸ h.1))


#print axioms off
#print axioms feet
#print axioms separate
#print axioms must_enter
#print axioms reach
#print axioms tails

end Initial
end GNRS.Route
