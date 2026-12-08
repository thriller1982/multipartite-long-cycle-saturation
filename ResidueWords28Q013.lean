import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q1_10 : qGoal base v1 e10 :=
  qIndexed_sound base (p:=[v1, v2, v3, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v27, v10, v14, v12, v13, v9, v0, v5, v7])
    (q:=[e1, e2, e11, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e35, e38, e13, e16, e15, e12, e39, e8, e4]) (by decide)

theorem q1_11 : qGoal base v1 e11 :=
  qIndexed_sound base (p:=[v1, v0, v9, v13, v12, v14, v10, v27, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v5, v7, v2, v3])
    (q:=[e0, e39, e12, e15, e16, e13, e38, e35, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5, e7, e4, e10, e2]) (by decide)

theorem q1_12 : qGoal base v1 e12 :=
  qIndexed_sound base (p:=[v1, v0, v5, v7, v2, v3, v8, v6, v4, v11, v26, v22, v18, v16, v19, v23, v20, v21, v17, v13, v12, v14, v10, v27, v24, v25, v9])
    (q:=[e0, e8, e4, e10, e2, e11, e5, e3, e41, e37, e31, e25, e22, e23, e26, e29, e27, e24, e18, e15, e16, e13, e38, e35, e33, e36]) (by decide)

theorem q1_13 : qGoal base v1 e13 :=
  qIndexed_sound base (p:=[v1, v0, v9, v13, v17, v16, v18, v14, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v6, v8, v5, v7, v2, v3, v10])
    (q:=[e0, e39, e12, e18, e21, e22, e19, e16, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e3, e5, e7, e4, e10, e2, e40]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
