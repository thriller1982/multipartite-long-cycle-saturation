import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q11_2 : qGoal base v11 e2 :=
  qIndexed_sound base (p:=[v11, v4, v6, v1, v0, v9, v13, v17, v16, v19, v15, v12, v14, v18, v22, v26, v24, v25, v21, v20, v23, v27, v10, v3, v8, v5, v7, v2])
    (q:=[e41, e3, e9, e0, e39, e12, e18, e21, e23, e20, e17, e16, e19, e25, e31, e34, e33, e30, e27, e29, e32, e38, e40, e11, e7, e4, e10]) (by decide)

theorem q11_3 : qGoal base v11 e3 :=
  qIndexed_sound base (p:=[v11, v4, v7, v2, v1, v0, v9, v13, v17, v16, v19, v15, v12, v14, v18, v22, v26, v24, v25, v21, v20, v23, v27, v10, v3, v8, v6])
    (q:=[e41, e6, e10, e1, e0, e39, e12, e18, e21, e23, e20, e17, e16, e19, e25, e31, e34, e33, e30, e27, e29, e32, e38, e40, e11, e5]) (by decide)

theorem q11_4 : qGoal base v11 e4 :=
  qIndexed_sound base (p:=[v11, v4, v7, v2, v3, v10, v27, v23, v20, v21, v25, v24, v26, v22, v18, v14, v12, v15, v19, v16, v17, v13, v9, v0, v1, v6, v8, v5])
    (q:=[e41, e6, e10, e2, e40, e38, e32, e29, e27, e30, e33, e34, e31, e25, e19, e16, e17, e20, e23, e21, e18, e12, e39, e0, e9, e5, e7]) (by decide)

theorem q11_5 : qGoal base v11 e5 :=
  qIndexed_sound base (p:=[v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v8, v5, v0, v1, v2, v7, v4, v6])
    (q:=[e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e11, e7, e8, e0, e1, e10, e6, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
