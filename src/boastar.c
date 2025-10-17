/////////////////////////////////////////////////////////////////////
// Carlos Hernandez
// All rights reserved
/////////////////////////////////////////////////////////////////////

#include "heap.h"
#include "node.h"
#include "include.h"
#include "boastar.h"
#include <stdio.h>
#include <stdlib.h>
#include <sys/time.h>
#include <unistd.h>

typedef struct gcosts {
    unsigned g1;
    unsigned g2;
    struct gcosts* next;
} gcosts;

gnode* graph_node;
unsigned num_gnodes;
unsigned adjacent_table[MAXNODES][MAXNEIGH];
unsigned pred_adjacent_table[MAXNODES][MAXNEIGH];
gcosts* prev_optimal_vals[MAXNODES];
snode* recycled_nodes[MAX_RECYCLE];
int next_recycled = 0;
unsigned goal, start;
gnode* start_state;
gnode* goal_state;
snode* start_node;
double w;

unsigned long long int stat_expansions = 0;
unsigned long long int stat_generated = 0;
unsigned long long int minf_solution = LARGE;
unsigned long long int stat_created = 0;

unsigned solutions[MAX_SOLUTIONS][2];
unsigned nsolutions = 0;
unsigned stat_pruned = 0;

void initialize_parameters() {
    start_state = &graph_node[start];
    goal_state = &graph_node[goal];
    stat_percolations = 0;
    for(int i = 0; i < num_gnodes; ++i){
        prev_optimal_vals[i] = NULL;
    }
}

int backward_dijkstra(int dim) {
    for (int i = 0; i < num_gnodes; ++i)
        graph_node[i].key = LARGE;
    emptyheap_dij();
    goal_state->key = 0;
    insertheap_dij(goal_state);

    while (topheap_dij() != NULL) {
        gnode* n;
        gnode* pred;
        short d;
        n = popheap_dij();
        if (dim == 1)
            n->h1 = n->key;
        else
            n->h2 = n->key;
        ++stat_expansions;
        for (d = 1; d < pred_adjacent_table[n->id][0] * 3; d += 3) {
            pred = &graph_node[pred_adjacent_table[n->id][d]];
            int new_weight = n->key + pred_adjacent_table[n->id][d + dim];
            if (pred->key > new_weight) {
                pred->key = new_weight;
                insertheap_dij(pred);
            }
        }
    }
    return 1;
}

snode* new_node() {
    snode* state = (snode*)malloc(sizeof(snode));
    state->heapindex = 0;
    return state;
}

int safe_local_prune(int node, unsigned g1, unsigned g2, int insert){
    gcosts* costs = prev_optimal_vals[node];
    if(!costs){
        if(insert){
            costs = malloc(sizeof(gnode));
            costs->g1 = g1;
            costs->g2 = g2;
            costs->next = NULL;
            prev_optimal_vals[node] = costs;
        }
        return 0;
    }
    while(costs){
        if(g1 >= costs->g1 && g2 >= costs->g2 && (insert == 1 || (costs->g1 != g1 && costs->g2 != g2))){
            //printf("Pruned by previous costs g1 %u g2 %u\n", costs->g1, costs->g2);
            return 1;
        }
        costs = costs->next;
    }
    if(!insert) return 0;
    costs = prev_optimal_vals[node];
    while(costs){
        if(g1 <= costs->g1 && g2 <= costs->g2){
            costs->g1 = g1;
            costs->g2 = g2;
            return 0;
        }
        if(!costs->next){
            gcosts *new_costs = malloc(sizeof(gnode));
            new_costs->g1 = g1;
            new_costs->g2 = g2;
            new_costs->next = NULL;
            costs->next = new_costs;
            return 0;
        }
        costs = costs->next;
    }
}

void find_top_left_path(){
    snode* n = new_node();
    ++stat_created;
    n->state = start;
    n->g1 = 0;
    n->g2 = 0;
    n->key = 0;
    n->searchtree = NULL;

    while(n->state != goal){
        short best_d = -1;
        double best_key = LARGE;
        for (short d = 1; d < adjacent_table[n->state][0] * 3; d += 3) {
            double newk1, newk2, newkey;
            unsigned nsucc = adjacent_table[n->state][d];
            unsigned cost1 = adjacent_table[n->state][d + 1];
            unsigned cost2 = adjacent_table[n->state][d + 2];

            unsigned newg1 = n->g1 + cost1;
            unsigned newg2 = n->g2 + cost2;
            unsigned h1 = graph_node[nsucc].h1;
            unsigned h2 = graph_node[nsucc].h2;
            newk1 = newg1 + h1;
            newk2 = newg2 + h2;
            newkey = newk1 * (double)BASE + newk2;

            if(newkey < best_key || best_d == -1){
                best_d = d;
                best_key = newkey;
            }
        }

        snode* succ;
        double newk1, newk2, newkey;
        unsigned nsucc = adjacent_table[n->state][best_d];
        unsigned cost1 = adjacent_table[n->state][best_d + 1];
        unsigned cost2 = adjacent_table[n->state][best_d + 2];

        unsigned newg1 = n->g1 + cost1;
        unsigned newg2 = n->g2 + cost2;
        unsigned h1 = graph_node[nsucc].h1;
        unsigned h2 = graph_node[nsucc].h2;
        newk1 = newg1 + h1;
        newk2 = newg2 + h2;
        newkey = newk1 * (double)BASE + newk2;

        succ = new_node();
        ++stat_created;

        succ->state = nsucc;
        stat_generated++;

        succ->searchtree = n;
        succ->g1 = newg1;
        succ->g2 = newg2;
        succ->key = newkey;
        n = succ;
    }

    /*solutions[nsolutions][0] = n->g1;
    solutions[nsolutions][1] = n->g2;
    nsolutions++;*/
    minf_solution = w*n->g2 + 1;

    // Free memory
    while(n){
        snode* next = n->searchtree;
        free(n);
        n = next;
    }
}

int boastar() {
    stat_pruned = 0;

    emptyheap();

    start_node = new_node();
    ++stat_created;
    start_node->state = start;
    start_node->g1 = 0;
    start_node->g2 = 0;
    start_node->key = 0;
    start_node->searchtree = NULL;
    insertheap(start_node);

    stat_expansions = 0;

    while (topheap() != NULL) {
        snode* n = popheap(); //best node in open
        //printf("\n%u: g1 %u g2 %u\n", n->state + 1, n->g1, n->g2);
        short d;

        if (safe_local_prune(n->state, n->g1, n->g2, 0) || n->g2 + graph_node[n->state].h2 >= minf_solution) {
            //if(n->g2 + graph_node[n->state].h2 >= minf_solution) printf("Pruned by minf %llu\n", minf_solution);
            stat_pruned++;
            if (next_recycled < MAX_RECYCLE) {
                recycled_nodes[next_recycled++] = n;
            }
            continue;
        }

        graph_node[n->state].gmin = n->g2;

        if (n->state == goal) {
            //printf("GOAL [%d,%d] nsolutions:%d expanded:%llu generated:%llu heapsize:%d pruned:%d\n", n->g1, n->g2, nsolutions, stat_expansions, stat_generated, sizeheap(), stat_pruned);
            while(nsolutions > 0 && solutions[nsolutions-1][0] >= n->g1)
                nsolutions--;
            solutions[nsolutions][0] = n->g1;
            solutions[nsolutions][1] = n->g2;
            nsolutions++;
            if (nsolutions >= MAX_SOLUTIONS) {
                printf("Maximum number of solutions reached, increase MAX_SOLUTIONS!\n");
                exit(1);
            }
            if (minf_solution > n->g2)
                minf_solution = n->g2;
            continue;
        }

        ++stat_expansions;

        for (d = 1; d < adjacent_table[n->state][0] * 3; d += 3) {
            snode* succ;
            double newk1, newk2, newkey;
            unsigned nsucc = adjacent_table[n->state][d];
            unsigned cost1 = adjacent_table[n->state][d + 1];
            unsigned cost2 = adjacent_table[n->state][d + 2];

            unsigned newg1 = n->g1 + cost1;
            unsigned newg2 = n->g2 + cost2;
            unsigned h1 = graph_node[nsucc].h1;
            unsigned h2 = graph_node[nsucc].h2;

            //printf("Expanding %u g1 %u g2 %u\n", nsucc + 1, cost1, cost2);

            if (safe_local_prune(nsucc, newg1, newg2, 1) || newg2 + h2 >= minf_solution)
                continue;

            newk1 = newg1 + w * h1;
            newk2 = newg2 + h2;

            if (next_recycled > 0) { //to reuse pruned nodes in memory
                succ = recycled_nodes[--next_recycled];
            }
            else {
                succ = new_node();
                ++stat_created;
            }

            succ->state = nsucc;
            stat_generated++;

            newkey = newk1 * (double)BASE + newk2;
            succ->searchtree = n;
            succ->g1 = newg1;
            succ->g2 = newg2;
            succ->key = newkey;
            insertheap(succ);
        }
    }

    return nsolutions > 0;
}

/* ------------------------------------------------------------------------------*/
void call_boastar() {
    float runtime;
    struct timeval tstart, tend;
    unsigned long long min_cost;
    unsigned long long min_time;
    nsolutions = 0;

    initialize_parameters();

    gettimeofday(&tstart, NULL);

    //Dijkstra h1
    if (backward_dijkstra(1))
        min_cost = start_state->h1;
    //Dijkstra h2
    if (backward_dijkstra(2))
        min_time = start_state->h2;

    //Find top-left
    find_top_left_path();
    
    //BOA*
    boastar();

    gettimeofday(&tend, NULL);
    runtime = 1.0 * (tend.tv_sec - tstart.tv_sec) + 1.0 * (tend.tv_usec - tstart.tv_usec) / 1000000.0;
    for(int i = 0; i < nsolutions; i++)
        printf("GOAL [%d,%d]\n", solutions[i][0], solutions[i][1]);
    printf("nsolutions:%d Runtime(ms):%f Generated: %llu statexpanded1:%llu\n", nsolutions, runtime*1000, stat_generated, stat_expansions);
    /*printf("%lld;%lld;%d;%f;%llu;%llu;%llu\n",
        start_state->id + 1,
        goal_state->id + 1,
        nsolutions,
        runtime * 1000,
        stat_generated,
        stat_expansions,
        stat_created);*/
}
