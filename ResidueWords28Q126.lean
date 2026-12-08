import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q12_0 : qGoal base v12 e0 :=
  qIndexed_sound base (p:=[v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v7, v5, v8, v6, v1, v2, v3, v10, v14, v18, v16, v17, v13, v9, v0])
    (q:=[e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e6, e4, e7, e5, e9, e1, e2, e40, e13, e19, e22, e21, e18, e12, e39]) (by decide)

theorem q12_1 : qGoal base v12 e1 :=
  qIndexed_sound base (p:=[v12, v13, v9, v25, v24, v26, v22, v20, v21, v17, v16, v18, v14, v10, v27, v23, v19, v15, v11, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e15, e12, e36, e33, e34, e31, e28, e27, e24, e21, e22, e19, e13, e38, e32, e26, e20, e14, e41, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q12_2 : qGoal base v12 e2 :=
  qIndexed_sound base (p:=[v12, v13, v9, v25, v24, v27, v23, v19, v15, v11, v26, v22, v20, v21, v17, v16, v18, v14, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e15, e12, e36, e33, e35, e32, e26, e20, e14, e37, e31, e28, e27, e24, e21, e22, e19, e13, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q12_3 : qGoal base v12 e3 :=
  qIndexed_sound base (p:=[v12, v15, v19, v16, v18, v14, v10, v3, v2, v7, v5, v8, v6, v1, v0, v9, v13, v17, v21, v25, v24, v27, v23, v20, v22, v26, v11, v4])
    (q:=[e17, e20, e23, e22, e19, e13, e40, e2, e10, e4, e7, e5, e9, e0, e39, e12, e18, e24, e30, e33, e35, e32, e29, e28, e31, e37, e41]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
