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

func decode(line string) ([]uint32, int) {
	b := []byte(line)
	n := int(b[0] - 63)
	g := make([]uint32, n)
	pos := 0
	idx := 1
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
	return g, n
}

type Solver struct {
	n        int
	full     uint32
	adj      []uint32
	alpha    []uint8
	candMask []uint16
	candVerts [][]int
	cap      []int
	h, r     int
	count    int
	capCount int
}

func newSolver(g []uint32, h, r, capCount int) *Solver {
	n := len(g)
	full := uint32(1)<<uint(n) - 1
	alpha := make([]uint8, 1<<uint(n))
	for s := uint32(1); s <= full; s++ {
		v := 0
		x := s
		for x&1 == 0 {
			x >>= 1
			v++
		}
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
	sets := make([][]uint16, h+2)
	for m := uint32(0); m <= full; m++ {
		pc := popcount(m)
		if pc <= h+1 && int(alpha[m]) == pc {
			sets[pc] = append(sets[pc], uint16(m))
		}
	}
	var candMask []uint16
	var candVerts [][]int
	for k := lower; k <= h; k++ {
		for _, m := range sets[k] {
			verts := make([]int, 0, k)
			x := uint32(m)
			for x != 0 {
				v := trailing(x)
				verts = append(verts, v)
				x &= x - 1
			}
			candMask = append(candMask, m)
			candVerts = append(candVerts, verts)
		}
	}
	cap := make([]int, n)
	for i := 0; i < n; i++ {
		cap[i] = h + 1 - popcount(g[i])
	}
	return &Solver{n, full, g, alpha, candMask, candVerts, cap, h, r, 0, capCount}
}

func trailing(x uint32) int {
	v := 0
	for x&1 == 0 {
		x >>= 1
		v++
	}
	return v
}

func popcount(x uint32) int {
	c := 0
	for x != 0 {
		x &= x - 1
		c++
	}
	return c
}

func (s *Solver) obstruction(p []uint16, mask uint16) bool {
	lp := len(p)
	lim := 1 << uint(lp)
	for sub := 1; sub < lim; sub++ {
		l := popcount(uint32(sub))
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
		avail := s.full & ^u
		if int(s.alpha[avail]) >= target {
			return true
		}
	}
	return false
}

func (s *Solver) visit(p []uint16, start int) {
	if s.count >= s.capCount {
		return
	}
	if len(p) == s.r {
		s.count++
		return
	}
	for idx := start; idx < len(s.candMask); idx++ {
		if s.count >= s.capCount {
			return
		}
		mask := s.candMask[idx]
		verts := s.candVerts[idx]
		ok := true
		for _, v := range verts {
			if s.cap[v] <= 0 {
				ok = false
				break
			}
		}
		if !ok {
			continue
		}
		if s.obstruction(p, mask) {
			continue
		}
		for _, v := range verts {
			s.cap[v]--
		}
		p = append(p, mask)
		s.visit(p, idx)
		p = p[:len(p)-1]
		for _, v := range verts {
			s.cap[v]++
		}
	}
}

func (s *Solver) run() int {
	var p []uint16
	s.visit(p, 0)
	return s.count
}

func main() {
	path := "r36_16.g6"
	if len(os.Args) > 1 {
		path = os.Args[1]
	}
	capCount := 20
	if len(os.Args) > 2 {
		capCount, _ = strconv.Atoi(os.Args[2])
	}
	f, err := os.Open(path)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	var lines []string
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		l := strings.TrimSpace(sc.Text())
		if l != "" {
			lines = append(lines, l)
		}
	}
	fmt.Println("graphs", len(lines), "threads", runtime.NumCPU())
	t0 := time.Now()
	type job struct{ gi int; line string }
	jobs := make(chan job)
	var mu sync.Mutex
	counts := make([]int, 8)
	examples := make([][]int, 8)
	var wg sync.WaitGroup
	nw := runtime.NumCPU()
	for w := 0; w < nw; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := range jobs {
				g, n := decode(j.line)
				if n != 16 {
					continue
				}
				var local [8]int
				for r := 1; r <= 7; r++ {
					s := newSolver(g, 5, r, capCount)
					c := s.run()
					if c > 0 {
						local[r] = c
					}
				}
				mu.Lock()
				for r := 1; r <= 7; r++ {
					if local[r] > 0 {
						counts[r]++
						if len(examples[r]) < 20 {
							examples[r] = append(examples[r], j.gi)
						}
					}
				}
				mu.Unlock()
			}
		}()
	}
	for i, l := range lines {
		jobs <- job{i, l}
	}
	close(jobs)
	wg.Wait()
	fmt.Println("counts_by_r", counts[1:])
	for r := 1; r <= 7; r++ {
		fmt.Printf("r=%d graphs=%d examples=%v\n", r, counts[r], examples[r])
	}
	fmt.Println("time", time.Since(t0))
}
