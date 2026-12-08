import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q5_10 : qGoal base v5 e10 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v10, v14, v18, v16, v17, v21, v25, v24, v27, v23, v20, v22, v26, v11, v15, v12, v13, v9, v0, v1, v2])
    (q:=[e4, e6, e3, e5, e11, e40, e13, e19, e22, e21, e24, e30, e33, e35, e32, e29, e28, e31, e37, e14, e17, e15, e12, e39, e0, e1]) (by decide)

theorem q5_11 : qGoal base v5 e11 :=
  qIndexed_sound base (p:=[v5, v8, v6, v4, v7, v2, v1, v0, v9, v13, v12, v15, v11, v26, v22, v20, v23, v27, v24, v25, v21, v17, v16, v18, v14, v10, v3])
    (q:=[e7, e5, e3, e6, e10, e1, e0, e39, e12, e15, e17, e14, e37, e31, e28, e29, e32, e35, e33, e30, e24, e21, e22, e19, e13, e40]) (by decide)

theorem q5_12 : qGoal base v5 e12 :=
  qIndexed_sound base (p:=[v5, v0, v1, v2, v7, v4, v6, v8, v3, v10, v14, v18, v16, v17, v13, v12, v15, v19, v23, v27, v24, v26, v22, v20, v21, v25, v9])
    (q:=[e8, e0, e1, e10, e6, e3, e5, e11, e40, e13, e19, e22, e21, e18, e15, e17, e20, e26, e32, e35, e34, e31, e28, e27, e30, e36]) (by decide)

theorem q5_13 : qGoal base v5 e13 :=
  qIndexed_sound base (p:=[v5, v7, v2, v1, v0, v9, v13, v17, v16, v18, v14, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v6, v8, v3, v10])
    (q:=[e4, e10, e1, e0, e39, e12, e18, e21, e22, e19, e16, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e3, e5, e11, e40]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
