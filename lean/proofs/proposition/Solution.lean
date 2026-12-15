-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments

open scoped BigOperators
open D5.S3.Combinatorics.EdgeLabeling
open D5.S3.Combinatorics.EdgeLabeling.AceskaLortRippergerSparsest14
open D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments

open private label label_consecutive shifted_label_bijOn consecutive_join high_labels
  exists_high_indices
  from D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.Foundation

private theorem ornamentWeight {A : Type} [Fintype A]
    (D : Digraph A) (f : A → ℤ) (v : A) :
    weight D f v = DDMOGGeneralizedOrnamentArcs.weight D.Adj f v := by
  classical
  simp only [weight, DDMOGGeneralizedOrnamentArcs.weight, Set.mem_ofPred_eq,
    Finset.sum_sub_distrib]

private theorem ornamentReindexWeight {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (adj : B → B → Prop) (f : B → ℤ) (v : A) :
    DDMOGGeneralizedOrnamentArcs.weight (fun x y => adj (e x) (e y))
      (fun x => f (e x)) v = DDMOGGeneralizedOrnamentArcs.weight adj f (e v) := by
  classical
  unfold DDMOGGeneralizedOrnamentArcs.weight
  exact e.sum_comp (fun x =>
    (if adj x (e v) then f x else 0) - (if adj (e v) x then f x else 0))

open Classical in
private theorem ornamentFilterCard {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (p : B → Prop) :
    ((Finset.univ : Finset A).filter (fun x => p (e x))).card =
      ((Finset.univ : Finset B).filter p).card := by
  calc
    _ = Fintype.card {x : A // p (e x)} := by rw [Fintype.card_subtype]
    _ = Fintype.card {y : B // p y} := Fintype.card_congr
      { toFun := fun x => ⟨e x.val, x.property⟩
        invFun := fun y => ⟨e.symm y.val, by simpa only [e.apply_symm_apply] using y.property⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
    _ = _ := by rw [Fintype.card_subtype]

/-- Index each label block in increasing order to identify the two feasible sets. -/
private theorem ornamentCounts_eq (s k : ℕ) :
    DDMOGGeneralizedOrnamentArcs.feasibleArcCounts s k = Counts s k := by
  classical
  apply Set.ext
  intro m
  constructor
  · rintro ⟨n, adj, horiented, hbase, hjoint, hsites, harcs⟩
    let G : Digraph (Fin n) := ⟨fun a b => adj (.inl a) (.inl b)⟩
    let H : Digraph (Fin k) := ⟨fun a b => adj (.inr a) (.inr b)⟩
    let g (i : Fin n) : ℤ := (i.val : ℤ) + 1
    let h (j : Fin k) : ℤ := (n : ℤ) + (j.val : ℤ) + 1
    let toHigh (i : Fin n) (j : Fin k) := adj (.inl i) (.inr j)
    let toBase (j : Fin k) (i : Fin n) := adj (.inr j) (.inl i)
    have hJoinAdj : (join G H toHigh toBase).Adj = adj := by
      funext u v
      cases u <;> cases v <;> rfl
    have hJoinLabels : Sum.elim g h = @DDMOGGeneralizedOrnamentArcs.label n k := by
      funext u
      cases u <;> rfl
    have hg : IsConsecutiveLabeling g := label_consecutive n
    have hh : Set.BijOn h Set.univ
        (Set.Icc ((Fintype.card (Fin n) : ℤ) + 1)
          ((Fintype.card (Fin n) : ℤ) + Fintype.card (Fin k))) := by
      simpa only [Fintype.card_fin, h, label, add_assoc] using shifted_label_bijOn n k
    refine ⟨Fin n, Fin k, inferInstance, inferInstance, G, g, H, h, toHigh, toBase,
      by simp, ⟨⟨hg, 0, ?_⟩, ?_, ⟨consecutive_join hg hh, 0, ?_⟩, ?_⟩, ?_⟩
    · intro i
      rw [ornamentWeight]
      exact hbase i
    · rw [hJoinAdj]
      exact horiented
    · intro u
      rw [ornamentWeight, hJoinAdj, hJoinLabels]
      exact hjoint u
    · simpa only [sites, toHigh, toBase] using hsites
    · rw [edgeCount, Fintype.card_subtype]
      exact harcs
  · rintro ⟨V, W, _, _, G, g, H, h, toHigh, toBase, hk, attachment, harcs⟩
    let n := Fintype.card V
    have hg : Set.BijOn g Set.univ (Set.Icc ((0 : ℤ) + 1) ((0 : ℤ) + n)) := by
      simpa only [IsConsecutiveLabeling, n, zero_add] using attachment.baseDDM.1
    have hh : Set.BijOn h Set.univ (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + k)) := by
      simpa only [n, hk] using high_labels attachment
    obtain ⟨baseIndex, hBaseIndex⟩ := exists_high_indices 0 n hg
    obtain ⟨highIndex, hHighIndex⟩ := exists_high_indices n k hh
    let vertexIndex := baseIndex.sumCongr highIndex
    let joined := join G H toHigh toBase
    let adj (u v : DDMOGGeneralizedOrnamentArcs.Vertex n k) :=
      joined.Adj (vertexIndex u) (vertexIndex v)
    have hBaseLabels : (fun i : Fin n => g (baseIndex i)) =
        (fun i : Fin n => (i.val : ℤ) + 1) := by
      funext i
      simpa only [Nat.cast_zero, zero_add, label] using hBaseIndex i
    have hJoinLabels : (fun u => Sum.elim g h (vertexIndex u)) =
        @DDMOGGeneralizedOrnamentArcs.label n k := by
      funext u
      cases u with
      | inl i => exact congrFun hBaseLabels i
      | inr j =>
          change h (highIndex j) = (n : ℤ) + (j.val : ℤ) + 1
          simpa only [label, add_assoc] using hHighIndex j
    refine ⟨n, adj, ?_, ?_, ?_, ?_, ?_⟩
    · apply asymm_def.mpr
      intro u v huv hvu
      exact (asymm_def.mp attachment.oriented huv) hvu
    · intro i
      have hw := ornamentReindexWeight baseIndex G.Adj g i
      rw [hBaseLabels, ← ornamentWeight G g (baseIndex i)] at hw
      exact hw.trans (DDMOGSparsest24.weight_eq_zero attachment.baseDDM (baseIndex i))
    · intro u
      have hw := ornamentReindexWeight vertexIndex joined.Adj (Sum.elim g h) u
      rw [hJoinLabels, ← ornamentWeight joined (Sum.elim g h) (vertexIndex u)] at hw
      exact hw.trans (DDMOGSparsest24.weight_eq_zero attachment.jointDDM (vertexIndex u))
    · have hSite (i : Fin n) :
          (∃ j : Fin k, adj (.inl i) (.inr j) ∨ adj (.inr j) (.inl i)) ↔
            (∃ x : W, toHigh (baseIndex i) x ∨ toBase x (baseIndex i)) := by
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨highIndex j, hj⟩
        · rintro ⟨x, hx⟩
          refine ⟨highIndex.symm x, ?_⟩
          change toHigh (baseIndex i) (highIndex (highIndex.symm x)) ∨
            toBase (highIndex (highIndex.symm x)) (baseIndex i)
          simpa only [highIndex.apply_symm_apply] using hx
      have hCard := ornamentFilterCard baseIndex (fun i => ∃ x : W, toHigh i x ∨ toBase x i)
      refine Eq.trans (congrArg Finset.card ?_) (hCard.trans ?_)
      · apply Finset.ext
        intro i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hSite i
      · refine Eq.trans (congrArg Finset.card ?_) attachment.card_sites
        apply Finset.ext
        intro v
        simp only [sites, Finset.mem_filter]
    · change ((Finset.univ : Finset (Fin k × Fin k)).filter
          (fun e => H.Adj (highIndex e.1) (highIndex e.2))).card = m
      calc
        _ = ((Finset.univ : Finset (W × W)).filter (fun e => H.Adj e.1 e.2)).card :=
          ornamentFilterCard (highIndex.prodCongr highIndex) (fun e => H.Adj e.1 e.2)
        _ = m := by
          rw [edgeCount, Fintype.card_subtype] at harcs
          exact harcs

theorem wishpool_solution : wishpool_target_prop := by
  intro s k hs _
  rw [ornamentCounts_eq s k]
  obtain ⟨hEmpty, hOne, hTwoFour, hTwoLarge, hThree, _⟩ := counts_classification s k hs
  refine ⟨hEmpty, ?_⟩
  intro hk
  by_cases hsOne : s = 1
  · simpa only [DDMOGGeneralizedOrnamentArcs.minimumArcCount, if_pos hsOne] using hOne hsOne hk
  by_cases hsTwo : s = 2
  · by_cases hkFour : k = 4
    · simpa only [DDMOGGeneralizedOrnamentArcs.minimumArcCount, if_neg hsOne,
        if_pos hsTwo, if_pos hkFour] using hTwoFour hsTwo hkFour
    · simpa only [DDMOGGeneralizedOrnamentArcs.minimumArcCount, if_neg hsOne,
        if_pos hsTwo, if_neg hkFour] using hTwoLarge hsTwo (by omega)
  · simpa only [DDMOGGeneralizedOrnamentArcs.minimumArcCount, if_neg hsOne, if_neg hsTwo]
      using hThree (by omega) hk
