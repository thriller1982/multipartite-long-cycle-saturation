import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q0_0 : qGoal base v0 e0 :=
  qIndexed_sound base (p:=[v0, v5, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v2, v1])
    (q:=[e8, e7, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e2, e1]) (by decide)

theorem q0_1 : qGoal base v0 e1 :=
  qIndexed_sound base (p:=[v0, v1, v6, v8, v5, v7, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v2])
    (q:=[e0, e9, e5, e7, e4, e6, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e2]) (by decide)

theorem q0_2 : qGoal base v0 e2 :=
  qIndexed_sound base (p:=[v0, v1, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v8, v5, v7, v2])
    (q:=[e0, e9, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e11, e7, e4, e10]) (by decide)

theorem q0_3 : qGoal base v0 e3 :=
  qIndexed_sound base (p:=[v0, v1, v6, v8, v5, v7, v2, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4])
    (q:=[e0, e9, e5, e7, e4, e10, e2, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41]) (by decide)

theorem negativeQ : qIndexed base v0 e0 [v0, v5, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v2, v1]
    [e0, e7, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e2, e1] = false := by decide
#print axioms negativeQ

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
