import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q22_0 : qGoal base v22 e0 :=
  qIndexed_sound base (p:=[v22, v20, v21, v25, v24, v26, v11, v4, v7, v5, v8, v6, v1, v2, v3, v10, v27, v23, v19, v15, v12, v14, v18, v16, v17, v13, v9, v0])
    (q:=[e28, e27, e30, e33, e34, e37, e41, e6, e4, e7, e5, e9, e1, e2, e40, e38, e32, e26, e20, e17, e16, e19, e22, e21, e18, e12, e39]) (by decide)

theorem q22_1 : qGoal base v22 e1 :=
  qIndexed_sound base (p:=[v22, v20, v21, v17, v16, v18, v14, v10, v27, v23, v19, v15, v12, v13, v9, v25, v24, v26, v11, v4, v6, v8, v3, v2, v7, v5, v0, v1])
    (q:=[e28, e27, e24, e21, e22, e19, e13, e38, e32, e26, e20, e17, e15, e12, e36, e33, e34, e37, e41, e3, e5, e11, e2, e10, e4, e8, e0]) (by decide)

theorem q22_2 : qGoal base v22 e2 :=
  qIndexed_sound base (p:=[v22, v20, v21, v17, v16, v18, v14, v12, v13, v9, v25, v24, v26, v11, v15, v19, v23, v27, v10, v3, v8, v6, v4, v7, v5, v0, v1, v2])
    (q:=[e28, e27, e24, e21, e22, e19, e16, e15, e12, e36, e33, e34, e37, e14, e20, e26, e32, e38, e40, e11, e5, e3, e6, e4, e8, e0, e1]) (by decide)

theorem q22_3 : qGoal base v22 e3 :=
  qIndexed_sound base (p:=[v22, v18, v14, v12, v15, v19, v16, v17, v13, v9, v0, v1, v6, v8, v5, v7, v2, v3, v10, v27, v23, v20, v21, v25, v24, v26, v11, v4])
    (q:=[e25, e19, e16, e17, e20, e23, e21, e18, e12, e39, e0, e9, e5, e7, e4, e10, e2, e40, e38, e32, e29, e27, e30, e33, e34, e37, e41]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
