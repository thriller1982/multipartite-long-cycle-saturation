import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q2_8 : qGoal base v2 e8 :=
  qIndexed_sound base (p:=[v2, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v7, v5, v8, v6, v1, v0])
    (q:=[e2, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e6, e4, e7, e5, e9, e0]) (by decide)

theorem q2_9 : qGoal base v2 e9 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v7, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v8, v6])
    (q:=[e1, e0, e8, e4, e6, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e11, e5]) (by decide)

theorem q2_10 : qGoal base v2 e10 :=
  qIndexed_sound base (p:=[v2, v1, v0, v5, v8, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v7])
    (q:=[e1, e0, e8, e7, e11, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e6]) (by decide)

theorem q2_11 : qGoal base v2 e11 :=
  qIndexed_sound base (p:=[v2, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v7, v5, v0, v1, v6, v8])
    (q:=[e2, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e6, e4, e8, e0, e9, e5]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
