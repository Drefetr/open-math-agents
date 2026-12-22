package main

import (
	"bufio"
	"fmt"
	"os"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"time"
)

func decode16(line string) []uint32 {
	b := []byte(line)
	n := int(b[0] - 63)
	g := make([]uint32, n)
	pos, idx := 0, 1
	for i := 0; i < n; i++ {
		for j := 0; j < i; j++ {
			bit := (b[idx+pos/6] - 63) >> (5 - uint(pos%6)) & 1
			if bit != 0 {
				g[i] |= 1 << uint(j)
				g[j] |= 1 << uint(i)
			}
			pos++
		}
	}
	return g
}
func pc(x uint32) int {
	c := 0
	for x != 0 {
		x &= x - 1
		c++
	}
	return c
}
func lowbit(x uint32) int {
	v := 0
	for x&1 == 0 {
		x >>= 1
		v++
	}
	return v
}

type Sol struct {
	n, h, r int
	full    uint32
	alpha   []uint8
	candM   []uint16
	candV   [][]int
	cap     []int
	out     [][]uint16
	limit   int
}

func makeSol(g []uint32, h, r, limit int) *Sol {
	n := len(g)
	full := uint32(1)<<uint(n) - 1
	alpha := make([]uint8, 1<<uint(n))
	for s := uint32(1); s <= full; s++ {
		v := lowbit(s)
		rest := s & ^(uint32(1) << uint(v))
		a := alpha[rest]
		b := uint8(1) + alpha[rest & ^g[v]]
		if b > a {
			alpha[s] = b
		} else {
			alpha[s] = a
		}
	}
	lower := 0
	if n+r >= 18 {
		lower = n + r - 18
	}
	var candM []uint16
	var candV [][]int
	for m := uint32(0); m <= full; m++ {
		p := pc(m)
		if p >= lower && p <= h && int(alpha[m]) == p {
			vs := make([]int, 0, p)
			for x := m; x != 0; {
				v := lowbit(x)
				vs = append(vs, v)
				x &= x - 1
			}
			candM = append(candM, uint16(m))
			candV = append(candV, vs)
		}
	}
	cap := make([]int, n)
	for i := 0; i < n; i++ {
		cap[i] = h + 1 - pc(g[i])
	}
	return &Sol{n: n, h: h, r: r, full: full, alpha: alpha, candM: candM, candV: candV, cap: cap, limit: limit}
}

func (s *Sol) obstruction(p []uint16, mask uint16) bool {
	lp := len(p)
	for sub := 1; sub < 1<<uint(lp); sub++ {
		l := pc(uint32(sub))
		target := s.h + 1 - l
		if target > 7 {
			continue
		}
		u := uint32(mask)
		for i := 0; i < lp; i++ {
			if (sub>>uint(i))&1 != 0 {
				u |= uint32(p[i])
			}
		}
		if int(s.alpha[s.full&^u]) >= target {
			return true
		}
	}
	return false
}
func (s *Sol) visit(p []uint16, start int) {
	if len(s.out) >= s.limit {
		return
	}
	if len(p) == s.r {
		q := append([]uint16(nil), p...)
		s.out = append(s.out, q)
		return
	}
	for idx := start; idx < len(s.candM); idx++ {
		if len(s.out) >= s.limit {
			return
		}
		m := s.candM[idx]
		vs := s.candV[idx]
		ok := true
		for _, v := range vs {
			if s.cap[v] <= 0 {
				ok = false
				break
			}
		}
		if !ok || s.obstruction(p, m) {
			continue
		}
		for _, v := range vs {
			s.cap[v]--
		}
		p = append(p, m)
		s.visit(p, idx)
		p = p[:len(p)-1]
		for _, v := range vs {
			s.cap[v]++
		}
	}
}
func (s *Sol) run() [][]uint16 {
	s.visit(nil, 0)
	return s.out
}

func addVertex(adj []uint32, mask uint32) []uint32 {
	newAdj := make([]uint32, len(adj)+1)
	copy(newAdj, adj)
	newRow := mask
	for i := 0; i < len(adj); i++ {
		if (mask>>uint(i))&1 != 0 {
			newAdj[i] |= 1 << uint(len(adj))
		}
	}
	newAdj[len(adj)] = newRow
	return newAdj
}

func hasIndepSize(adj []uint32, k int) bool {
	n := len(adj)
	full := uint32(1)<<uint(n) - 1
	neighAll := make([]uint32, n)
	for i := 0; i < n; i++ {
		neighAll[i] = adj[i]
	}
	var dfs func(cand uint32, need int) bool
	dfs = func(cand uint32, need int) bool {
		if need == 0 {
			return true
		}
		if pc(cand) < need {
			return false
		}
		x := cand
		for x != 0 {
			v := lowbit(x)
			x &= x - 1
			if dfs(cand&^((uint32(1)<<uint(v))|neighAll[v]), need-1) {
				return true
			}
			cand &^= uint32(1) << uint(v)
			if pc(cand) < need {
				return false
			}
		}
		return false
	}
	_ = full
	return dfs(full, k)
}

func compatible(g []uint32, h int, P, Q []uint16) bool {
	adj := make([]uint32, len(g))
	copy(adj, g)
	n0 := len(g)
	// append P
	for _, p := range P {
		adj = addVertex(adj, uint32(p))
	}
	// append Q with cross edges to P vertices whose W-mask disjoint
	for _, q := range Q {
		mask := uint32(q)
		for i, p := range P {
			if p&q == 0 {
				mask |= uint32(1) << uint(n0+i)
			}
		}
		adj = addVertex(adj, mask)
	}
	return !hasIndepSize(adj, h+3)
}

func main() {
	path := "r36_16.g6"
	if len(os.Args) > 1 {
		path = os.Args[1]
	}
	r1, r2 := 5, 5
	if len(os.Args) > 2 {
		r1, _ = strconv.Atoi(os.Args[2])
	}
	r2 = r1
	if len(os.Args) > 3 {
		r2, _ = strconv.Atoi(os.Args[3])
	}
	lim := 1000
	if len(os.Args) > 4 {
		lim, _ = strconv.Atoi(os.Args[4])
	}
	f, _ := os.Open(path)
	sc := bufio.NewScanner(f)
	var lines []string
	for sc.Scan() {
		l := strings.TrimSpace(sc.Text())
		if l != "" {
			lines = append(lines, l)
		}
	}
	f.Close()
	t0 := time.Now()
	type res struct{ gi, nopt, npair, nself int }
	jobs := make(chan int)
	var wg sync.WaitGroup
	var mu sync.Mutex
	var results []res
	for w := 0; w < runtime.NumCPU(); w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for gi := range jobs {
				g := decode16(lines[gi])
				opts := makeSol(g, 5, r1, lim).run()
				opts2 := opts
				if r2 != r1 {
					opts2 = makeSol(g, 5, r2, lim).run()
				}
				npair, nself := 0, 0
				if len(opts) > 0 && len(opts2) > 0 {
					for i := 0; i < len(opts); i++ {
						if r1 == r2 && compatible(g, 5, opts[i], opts[i]) {
							nself++
						}
						for j := 0; j < len(opts2); j++ {
							if r1 == r2 && j <= i {
								continue
							}
							if compatible(g, 5, opts[i], opts2[j]) {
								npair++
							}
						}
					}
				}
				if len(opts) > 0 || len(opts2) > 0 {
					mu.Lock()
					results = append(results, res{gi, len(opts) + len(opts2), npair, nself})
					mu.Unlock()
				}
			}
		}()
	}
	for i := range lines {
		jobs <- i
	}
	close(jobs)
	wg.Wait()
	gwith := 0
	withpair := 0
	withself := 0
	maxopt := 0
	for _, x := range results {
		gwith++
		if x.npair > 0 {
			withpair++
		}
		if x.nself > 0 {
			withself++
		}
		if x.nopt > maxopt {
			maxopt = x.nopt
		}
	}
	fmt.Printf("r1=%d r2=%d graphs_with_opts=%d max_opts=%d graphs_with_pair=%d graphs_with_self=%d time=%v\n", r1, r2, gwith, maxopt, withpair, withself, time.Since(t0))
	cnt := 0
	for _, x := range results {
		if x.npair > 0 || x.nself > 0 {
			if cnt < 20 {
				fmt.Printf("  graph %d nopt=%d npair=%d nself=%d\n", x.gi, x.nopt, x.npair, x.nself)
			}
			cnt++
		}
	}
	fmt.Println("total graphs with any compatible pair/self", cnt)
}
